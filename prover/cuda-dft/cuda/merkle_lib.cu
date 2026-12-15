// GPU Merkle commitment backing a Plonky3 Mmcs.
// Matches p3: PaddingFreeSponge<16,8,8> (overwrite mode) leaf hash + TruncatedPermutation<2,8,16>
// compress, both over the width-16 Poseidon2 permutation.
// Single matrix, height n = power of 2. Canonical u32 in, canonical digests out.
// Arithmetic is Montgomery internally.
#include <cstdint>
#include <cuda_runtime.h>
#include "gen_consts_m.h"
__host__ __device__ __forceinline__ uint32_t fa(uint32_t a, uint32_t b) {
  uint32_t s = a + b;
  return s >= P ? s - P : s;
}
__host__ __device__ __forceinline__ uint32_t fd(uint32_t a) {
  return fa(a, a);
}
__host__ __device__ __forceinline__ uint32_t fm(uint32_t a, uint32_t b) {
  uint64_t t = (uint64_t)a * b;
  uint32_t m = (uint32_t)t * MU;
  uint64_t r = (t + (uint64_t)m * P) >> 32;
  return (uint32_t)(r >= P ? r - P : r);
}
__host__ __device__ __forceinline__ uint32_t fc(uint32_t a) {
  return fm(a, fm(a, a));
}
__device__ void extl(uint32_t* s) {
  for (int c = 0; c < 4; c++) {
    int b = c * 4;
    uint32_t x0 = s[b], x1 = s[b + 1], x2 = s[b + 2], x3 = s[b + 3];
    uint32_t t01 = fa(x0, x1), t23 = fa(x2, x3), t0123 = fa(t01, t23), ta = fa(t0123, x1), tb = fa(t0123, x3);
    s[b + 3] = fa(tb, fd(x0));
    s[b + 1] = fa(ta, fd(x2));
    s[b] = fa(ta, t01);
    s[b + 2] = fa(tb, t23);
  }
  uint32_t sm[4];
  for (int k = 0; k < 4; k++)
    sm[k] = fa(fa(s[k], s[4 + k]), fa(s[8 + k], s[12 + k]));
  for (int i = 0; i < 16; i++)
    s[i] = fa(s[i], sm[i % 4]);
}
__device__ void intl(uint32_t* s) {
  uint32_t fs2 = 0;
  for (int i = 0; i < 16; i++)
    fs2 = fa(fs2, s[i]);
  for (int i = 0; i < 16; i++)
    s[i] = fa(fs2, fm(s[i], DIAG[i]));
}
__device__ void perm(uint32_t* s) {
  extl(s);
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 16; i++)
      s[i] = fc(fa(s[i], EXT[k][i]));
    extl(s);
  }
  for (int k = 0; k < 20; k++) {
    s[0] = fc(fa(s[0], INTC[k]));
    intl(s);
  }
  for (int k = 0; k < 4; k++) {
    for (int i = 0; i < 16; i++)
      s[i] = fc(fa(s[i], EXT[4 + k][i]));
    extl(s);
  }
}
__device__ __forceinline__ uint32_t tomont_d(uint32_t c) {
  return fm(c, R2);
}
__host__ uint32_t frommont_h(uint32_t m) {
  return fm(m, 1);
}

__global__ void leafhash(const uint32_t* mat, uint32_t* dig, uint32_t n, uint32_t width) {
  uint64_t i = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n)
    return;
  uint32_t s[16];
  for (int j = 0; j < 16; j++)
    s[j] = 0;
  const uint32_t* row = mat + i * (uint64_t)width;
  for (uint32_t c = 0; c < width; c += 8) {
    uint32_t clen = (width - c) < 8 ? (width - c) : 8;
    for (uint32_t k = 0; k < clen; k++)
      s[k] = tomont_d(row[c + k]);
    perm(s);
  }
  for (int k = 0; k < 8; k++)
    dig[i * 8 + k] = s[k];
}
__global__ void comp(const uint32_t* in, uint32_t* out, uint64_t parents) {
  uint64_t i = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= parents)
    return;
  uint32_t s[16];
  for (int k = 0; k < 8; k++) {
    s[k] = in[(2 * i) * 8 + k];
    s[8 + k] = in[(2 * i + 1) * 8 + k];
  }
  perm(s);
  for (int k = 0; k < 8; k++)
    out[i * 8 + k] = s[k];
}
__host__ static uint64_t merkle_device_bytes(uint32_t n, uint32_t width) {
  uint64_t tot = (uint64_t)n * width;
  uint64_t half = (uint64_t)((n / 2 > 0) ? n / 2 : 1);
  return (tot + (uint64_t)n * 8 + half * 8) * 4ULL;
}
__host__ static bool vram_fits(uint64_t need) {
  size_t freeb = 0, totalb = 0;
  if (cudaMemGetInfo(&freeb, &totalb) != cudaSuccess)
    return false;
  return need + need / 10 <= (uint64_t)freeb;
}

// Layout: [layer0 n*8 | layer1 n/2*8 | ... | root 8], canonical; n is a power of 2.
// Nonzero return (CUDA error or insufficient VRAM) tells the caller to fall back to CPU.
// Builds all digest layers of an n-leaf matrix into layers_out (8*(2n-1) words); 0 on success.
extern "C" int gpu_merkle_layers(const uint32_t* mat, uint32_t n, uint32_t width, uint32_t* layers_out) {
  if (n == 0)
    return 1;
  if (!vram_fits(merkle_device_bytes(n, width)))
    return 2;
  uint64_t tot = (uint64_t)n * width;
  uint32_t *dmat = nullptr, *da = nullptr, *db = nullptr, *cur = nullptr, *nxt = nullptr;
  bool pinned = false;
  int rc = 0, T = 256;
  uint64_t off = 0, cnt = n;
  pinned = (cudaHostRegister((void*)mat, tot * 4, cudaHostRegisterDefault) == cudaSuccess);
  if (cudaMalloc(&dmat, tot * 4) != cudaSuccess) {
    rc = 10;
    goto done;
  }
  if (cudaMalloc(&da, (uint64_t)n * 8 * 4) != cudaSuccess) {
    rc = 11;
    goto done;
  }
  if (cudaMalloc(&db, (uint64_t)((n / 2 > 0 ? n / 2 : 1)) * 8 * 4) != cudaSuccess) {
    rc = 12;
    goto done;
  }
  if (cudaMemcpy(dmat, mat, tot * 4, cudaMemcpyHostToDevice) != cudaSuccess) {
    rc = 13;
    goto done;
  }
  if (pinned) {
    cudaHostUnregister((void*)mat);
    pinned = false;
  }
  leafhash<<<(n + T - 1) / T, T>>>(dmat, da, n, width);
  if (cudaGetLastError() != cudaSuccess) {
    rc = 14;
    goto done;
  }
  cur = da;
  nxt = db;
  if (cudaMemcpy(layers_out + off, cur, cnt * 8 * 4, cudaMemcpyDeviceToHost) != cudaSuccess) {
    rc = 15;
    goto done;
  }
  off += cnt * 8;
  while (cnt > 1) {
    uint64_t par = cnt / 2;
    comp<<<(par + T - 1) / T, T>>>(cur, nxt, par);
    if (cudaGetLastError() != cudaSuccess) {
      rc = 16;
      goto done;
    }
    if (cudaMemcpy(layers_out + off, nxt, par * 8 * 4, cudaMemcpyDeviceToHost) != cudaSuccess) {
      rc = 17;
      goto done;
    }
    off += par * 8;
    {
      uint32_t* t = cur;
      cur = nxt;
      nxt = t;
    }
    cnt = par;
  }
  if (cudaDeviceSynchronize() != cudaSuccess) {
    rc = 18;
    goto done;
  }
  for (uint64_t i = 0; i < off; i++)
    layers_out[i] = frommont_h(layers_out[i]);
done:
  if (pinned)
    cudaHostUnregister((void*)mat);
  if (dmat)
    cudaFree(dmat);
  if (da)
    cudaFree(da);
  if (db)
    cudaFree(db);
  return rc;
}
