import Specie.Block.DerivRest

/-!
Base-fee-next reconstruction gates (`BaseFeeNext.ogc338`, `ogc344`) on an abstract trace.
At the last block row (`pp 8`) the 32 bit columns hold the bits of the circuit's raw next fee
`E = bfE B pl ld` (mod 2^32). The two gates then say the header's base fee, as two 16-bit limbs,
is `E` clamped to `[2, 2^32 - 1]`. The definitions `bfS`..`bfE` give the circuit's integer
expression for the fee update; the per-column lemmas evaluate each trace column to it.
This module has no dependency on the ledger.
-/

set_option maxHeartbeats 8000000

namespace Specie.Block.BaseFeeAlg

open Specie.Machines.ColBuilder (col)

def bfS (pl ld : Int) : Int := if pl ≥ 65408 * ld then 1 else 0
def bfUsed (pl ld : Int) : Int := bfS pl ld * pl + (1 - bfS pl ld) * ld
def bfTau (pl ld : Int) : Int := bfS pl ld * 16744448 + (1 - bfS pl ld) * 256
def bfDen (pl ld : Int) : Int := bfS pl ld * 133955584 + (1 - bfS pl ld) * 2048
def bfC82 (pl ld : Int) : Int := if bfUsed pl ld ≥ bfTau pl ld then 1 else 0
def bfC83 (pl ld : Int) : Int := if bfUsed pl ld = bfTau pl ld then 1 else 0
def bfC84 (pl ld : Int) : Int := bfC82 pl ld * (1 - bfC83 pl ld)
def bfN (B pl ld : Int) : Int := B * ((2 * bfC82 pl ld - 1) * (bfUsed pl ld - bfTau pl ld))
def bfDelta (B pl ld : Int) : Int := bfN B pl ld / bfDen pl ld
def bfC85 (B pl ld : Int) : Int := if bfDelta B pl ld = 0 then 1 else 0
def bfE (B pl ld : Int) : Int := B + (2 * bfC84 pl ld - 1) * bfDelta B pl ld + bfC84 pl ld * bfC85 B pl ld - (1 - bfC82 pl ld) * bfC85 B pl ld

section
variable (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) (hp : pp r 8 = 1)
include hp

theorem e5381 : Specie.Machines.ColBuilder.c5381 fr pp pub r = bfS (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5381, bfS, hp]; try rfl

theorem e5164 : Specie.Machines.ColBuilder.c5164 fr pp pub r = bfUsed (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5164, e5381 fr pp pub r hp, bfUsed, hp, one_mul]

theorem e5382 : Specie.Machines.ColBuilder.c5382 fr pp pub r = bfC82 (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5382, e5164 fr pp pub r hp, e5381 fr pp pub r hp, bfC82, bfTau, hp]; try rfl

theorem e5383 : Specie.Machines.ColBuilder.c5383 fr pp pub r = bfC83 (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5383, e5164 fr pp pub r hp, e5381 fr pp pub r hp, bfC83, bfTau, hp]; try rfl

theorem e5384 : Specie.Machines.ColBuilder.c5384 fr pp pub r = bfC84 (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5384, e5382 fr pp pub r hp, e5383 fr pp pub r hp, bfC84]; try rfl

theorem e5385 : Specie.Machines.ColBuilder.c5385 fr pp pub r = bfC85 (pub 160 + 65536 * pub 161) (pub 162) (pub 163) := by
  simp only [Specie.Machines.ColBuilder.c5385, e5164 fr pp pub r hp, e5381 fr pp pub r hp, e5382 fr pp pub r hp, bfC85, bfDelta, bfN, bfDen, bfTau, hp]; try rfl


theorem e5386 : Specie.Machines.ColBuilder.c5386 fr pp pub r = if bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) < 2 then 1 else 0 := by
  simp only [Specie.Machines.ColBuilder.c5386, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp]; try rfl

theorem e5387 : Specie.Machines.ColBuilder.c5387 fr pp pub r = if 4294967296 ≤ bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) then 1 else 0 := by
  simp only [Specie.Machines.ColBuilder.c5387, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp]; try rfl

theorem bit5329 : Specie.Machines.ColBuilder.c5329 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 1) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5329, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5330 : Specie.Machines.ColBuilder.c5330 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 2) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5330, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5331 : Specie.Machines.ColBuilder.c5331 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 4) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5331, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5332 : Specie.Machines.ColBuilder.c5332 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 8) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5332, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5333 : Specie.Machines.ColBuilder.c5333 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 16) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5333, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5334 : Specie.Machines.ColBuilder.c5334 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 32) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5334, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5335 : Specie.Machines.ColBuilder.c5335 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 64) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5335, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5336 : Specie.Machines.ColBuilder.c5336 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 128) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5336, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5337 : Specie.Machines.ColBuilder.c5337 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 256) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5337, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5338 : Specie.Machines.ColBuilder.c5338 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 512) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5338, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5339 : Specie.Machines.ColBuilder.c5339 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 1024) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5339, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5340 : Specie.Machines.ColBuilder.c5340 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 2048) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5340, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5341 : Specie.Machines.ColBuilder.c5341 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 4096) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5341, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5342 : Specie.Machines.ColBuilder.c5342 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 8192) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5342, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5343 : Specie.Machines.ColBuilder.c5343 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 16384) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5343, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5344 : Specie.Machines.ColBuilder.c5344 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 32768) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5344, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5345 : Specie.Machines.ColBuilder.c5345 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 65536) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5345, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5346 : Specie.Machines.ColBuilder.c5346 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 131072) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5346, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5347 : Specie.Machines.ColBuilder.c5347 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 262144) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5347, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5348 : Specie.Machines.ColBuilder.c5348 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 524288) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5348, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5349 : Specie.Machines.ColBuilder.c5349 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 1048576) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5349, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5350 : Specie.Machines.ColBuilder.c5350 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 2097152) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5350, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5351 : Specie.Machines.ColBuilder.c5351 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 4194304) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5351, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5352 : Specie.Machines.ColBuilder.c5352 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 8388608) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5352, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5353 : Specie.Machines.ColBuilder.c5353 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 16777216) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5353, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5354 : Specie.Machines.ColBuilder.c5354 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 33554432) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5354, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5355 : Specie.Machines.ColBuilder.c5355 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 67108864) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5355, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5356 : Specie.Machines.ColBuilder.c5356 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 134217728) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5356, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5357 : Specie.Machines.ColBuilder.c5357 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 268435456) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5357, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5358 : Specie.Machines.ColBuilder.c5358 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 536870912) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5358, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5359 : Specie.Machines.ColBuilder.c5359 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 1073741824) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5359, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

theorem bit5360 : Specie.Machines.ColBuilder.c5360 fr pp pub r = (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) % 4294967296 / 2147483648) % 2 := by
  simp only [Specie.Machines.ColBuilder.c5360, e5384 fr pp pub r hp, e5382 fr pp pub r hp, e5385 fr pp pub r hp, e5381 fr pp pub r hp, e5164 fr pp pub r hp, bfE, bfDelta, bfN, bfDen, bfTau, bfC84, bfC82, bfC83, bfUsed, bfS, bfC85, hp, one_mul]; try rfl

end

theorem col5329 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5329 fr pp pub r = Specie.Machines.ColBuilder.c5329 fr pp pub r := rfl

theorem col5330 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5330 fr pp pub r = Specie.Machines.ColBuilder.c5330 fr pp pub r := rfl

theorem col5331 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5331 fr pp pub r = Specie.Machines.ColBuilder.c5331 fr pp pub r := rfl

theorem col5332 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5332 fr pp pub r = Specie.Machines.ColBuilder.c5332 fr pp pub r := rfl

theorem col5333 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5333 fr pp pub r = Specie.Machines.ColBuilder.c5333 fr pp pub r := rfl

theorem col5334 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5334 fr pp pub r = Specie.Machines.ColBuilder.c5334 fr pp pub r := rfl

theorem col5335 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5335 fr pp pub r = Specie.Machines.ColBuilder.c5335 fr pp pub r := rfl

theorem col5336 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5336 fr pp pub r = Specie.Machines.ColBuilder.c5336 fr pp pub r := rfl

theorem col5337 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5337 fr pp pub r = Specie.Machines.ColBuilder.c5337 fr pp pub r := rfl

theorem col5338 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5338 fr pp pub r = Specie.Machines.ColBuilder.c5338 fr pp pub r := rfl

theorem col5339 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5339 fr pp pub r = Specie.Machines.ColBuilder.c5339 fr pp pub r := rfl

theorem col5340 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5340 fr pp pub r = Specie.Machines.ColBuilder.c5340 fr pp pub r := rfl

theorem col5341 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5341 fr pp pub r = Specie.Machines.ColBuilder.c5341 fr pp pub r := rfl

theorem col5342 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5342 fr pp pub r = Specie.Machines.ColBuilder.c5342 fr pp pub r := rfl

theorem col5343 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5343 fr pp pub r = Specie.Machines.ColBuilder.c5343 fr pp pub r := rfl

theorem col5344 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5344 fr pp pub r = Specie.Machines.ColBuilder.c5344 fr pp pub r := rfl

theorem col5345 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5345 fr pp pub r = Specie.Machines.ColBuilder.c5345 fr pp pub r := rfl

theorem col5346 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5346 fr pp pub r = Specie.Machines.ColBuilder.c5346 fr pp pub r := rfl

theorem col5347 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5347 fr pp pub r = Specie.Machines.ColBuilder.c5347 fr pp pub r := rfl

theorem col5348 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5348 fr pp pub r = Specie.Machines.ColBuilder.c5348 fr pp pub r := rfl

theorem col5349 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5349 fr pp pub r = Specie.Machines.ColBuilder.c5349 fr pp pub r := rfl

theorem col5350 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5350 fr pp pub r = Specie.Machines.ColBuilder.c5350 fr pp pub r := rfl

theorem col5351 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5351 fr pp pub r = Specie.Machines.ColBuilder.c5351 fr pp pub r := rfl

theorem col5352 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5352 fr pp pub r = Specie.Machines.ColBuilder.c5352 fr pp pub r := rfl

theorem col5353 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5353 fr pp pub r = Specie.Machines.ColBuilder.c5353 fr pp pub r := rfl

theorem col5354 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5354 fr pp pub r = Specie.Machines.ColBuilder.c5354 fr pp pub r := rfl

theorem col5355 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5355 fr pp pub r = Specie.Machines.ColBuilder.c5355 fr pp pub r := rfl

theorem col5356 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5356 fr pp pub r = Specie.Machines.ColBuilder.c5356 fr pp pub r := rfl

theorem col5357 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5357 fr pp pub r = Specie.Machines.ColBuilder.c5357 fr pp pub r := rfl

theorem col5358 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5358 fr pp pub r = Specie.Machines.ColBuilder.c5358 fr pp pub r := rfl

theorem col5359 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5359 fr pp pub r = Specie.Machines.ColBuilder.c5359 fr pp pub r := rfl

theorem col5360 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5360 fr pp pub r = Specie.Machines.ColBuilder.c5360 fr pp pub r := rfl

theorem col5386 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5386 fr pp pub r = Specie.Machines.ColBuilder.c5386 fr pp pub r := rfl

theorem col5387 (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (r : Nat) :
    col 5387 fr pp pub r = Specie.Machines.ColBuilder.c5387 fr pp pub r := rfl


theorem Eaux (B u tau den c82 c83 c84 delta c85 : Int) (hB : 2 ≤ B) (hu : 0 ≤ u) (ht : 0 < tau) (hden : den = 8 * tau)
    (h82 : c82 = if u ≥ tau then 1 else 0) (h83 : c83 = if u = tau then 1 else 0) (h84 : c84 = c82 * (1 - c83))
    (hdelta : delta = B * ((2 * c82 - 1) * (u - tau)) / den) (h85 : c85 = if delta = 0 then 1 else 0) :
    1 ≤ B + (2 * c84 - 1) * delta + c84 * c85 - (1 - c82) * c85 := by
  have hdp : 0 < den := by omega
  rcases lt_trichotomy u tau with hlt | heq | hgt
  · have e82 : c82 = 0 := by rw [h82, if_neg (by omega)]
    have e83 : c83 = 0 := by rw [h83, if_neg (by omega)]
    have e84 : c84 = 0 := by rw [h84, e82]; ring
    rw [e82] at hdelta
    have hN : B * ((2 * 0 - 1) * (u - tau)) < B * den := by
      have : (2 * 0 - 1) * (u - tau) = tau - u := by ring
      rw [this]
      have h1 : tau - u ≤ tau := by omega
      have h2 : tau - u < den := by omega
      exact Int.mul_lt_mul_of_pos_left h2 (by omega)
    have hd : delta < B := by
      rw [hdelta]; exact Int.ediv_lt_of_lt_mul hdp (by linarith)
    rw [e84, e82]
    by_cases h0 : delta = 0
    · rw [h85, if_pos h0]; omega
    · rw [h85, if_neg h0]; omega
  · have e82 : c82 = 1 := by rw [h82, if_pos (by omega)]
    have e83 : c83 = 1 := by rw [h83, if_pos heq]
    have e84 : c84 = 0 := by rw [h84, e82, e83]; ring
    have hd : delta = 0 := by rw [hdelta, e82, heq]; simp
    rw [e84, e82, hd]; ring_nf; omega
  · have e82 : c82 = 1 := by rw [h82, if_pos (by omega)]
    have e83 : c83 = 0 := by rw [h83, if_neg (by omega)]
    have e84 : c84 = 1 := by rw [h84, e82, e83]; ring
    have hN : 0 ≤ B * ((2 * c82 - 1) * (u - tau)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by rw [e82]; omega) (by omega))
    have hd : 0 ≤ delta := by rw [hdelta]; exact Int.ediv_nonneg hN (by omega)
    rw [e84, e82]
    by_cases h0 : delta = 0
    · rw [h85, if_pos h0]; omega
    · rw [h85, if_neg h0]; omega

/-- The raw next fee is at least 1 when the parent's fee is at least 2. -/
theorem bfE_ge (B pl ld : Int) (hB : 2 ≤ B) (hpl : 0 ≤ pl) (hld : 0 ≤ ld) : 1 ≤ bfE B pl ld := by
  have hU : 0 ≤ bfUsed pl ld := by unfold bfUsed bfS; split_ifs <;> omega
  have hT : 0 < bfTau pl ld := by unfold bfTau bfS; split_ifs <;> omega
  have hD : bfDen pl ld = 8 * bfTau pl ld := by unfold bfDen bfTau bfS; split_ifs <;> omega
  exact Eaux B (bfUsed pl ld) (bfTau pl ld) (bfDen pl ld) (bfC82 pl ld) (bfC83 pl ld) (bfC84 pl ld) (bfDelta B pl ld) (bfC85 B pl ld) hB hU hT hD rfl rfl rfl rfl rfl

theorem sum_lo8 (Y : Int) (h : 0 ≤ Y) : 0 + Y / 1 % 2 * 1 + Y / 2 % 2 * 2 + Y / 4 % 2 * 4 + Y / 8 % 2 * 8 + Y / 16 % 2 * 16 + Y / 32 % 2 * 32 + Y / 64 % 2 * 64 + Y / 128 % 2 * 128 = Y % 256 := by omega

theorem sum_b8 (Y : Int) (h : 0 ≤ Y) : 0 + Y / 256 % 2 * 1 + Y / 512 % 2 * 2 + Y / 1024 % 2 * 4 + Y / 2048 % 2 * 8 + Y / 4096 % 2 * 16 + Y / 8192 % 2 * 32 + Y / 16384 % 2 * 64 + Y / 32768 % 2 * 128 = Y / 256 % 256 := by omega

theorem sum_c8 (Y : Int) (h : 0 ≤ Y) : 0 + Y / 65536 % 2 * 1 + Y / 131072 % 2 * 2 + Y / 262144 % 2 * 4 + Y / 524288 % 2 * 8 + Y / 1048576 % 2 * 16 + Y / 2097152 % 2 * 32 + Y / 4194304 % 2 * 64 + Y / 8388608 % 2 * 128 = Y / 65536 % 256 := by omega

theorem sum_d8 (Y : Int) (h : 0 ≤ Y) : 0 + Y / 16777216 % 2 * 1 + Y / 33554432 % 2 * 2 + Y / 67108864 % 2 * 4 + Y / 134217728 % 2 * 8 + Y / 268435456 % 2 * 16 + Y / 536870912 % 2 * 32 + Y / 1073741824 % 2 * 64 + Y / 2147483648 % 2 * 128 = Y / 16777216 % 256 := by omega

theorem sat_bf_lo {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hp8 : ∀ r, pp r 8 = 0 ∨ pp r 8 = 1)
    (hB : 2 ≤ pub 160 + 65536 * pub 161) (hpl : 0 ≤ pub 162) (hld : 0 ≤ pub 163) (bf : Int)
    (hpb : pub 90 = bf % 65536 ∧ pub 91 = bf / 65536)
    (hbf : bf = min (max (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163)) 2) 4294967295) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_bf_lo := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.BaseFeeNext.ogc338 _ _ _ _ _ _ _ _ = 0
  have hpubT : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  simp only [Specie.Extracted.BaseFeeNext.ogc338, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr, hpubT]
  rcases hp8 r with hp | hp
  · rw [hp]; ring
  · simp only [col5329, col5330, col5331, col5332, col5333, col5334, col5335, col5336, col5337, col5338, col5339, col5340, col5341, col5342, col5343, col5344, col5386, col5387, bit5329 fr pp pub r hp, bit5330 fr pp pub r hp, bit5331 fr pp pub r hp, bit5332 fr pp pub r hp, bit5333 fr pp pub r hp, bit5334 fr pp pub r hp, bit5335 fr pp pub r hp, bit5336 fr pp pub r hp, bit5337 fr pp pub r hp, bit5338 fr pp pub r hp, bit5339 fr pp pub r hp, bit5340 fr pp pub r hp, bit5341 fr pp pub r hp, bit5342 fr pp pub r hp, bit5343 fr pp pub r hp, bit5344 fr pp pub r hp, e5386 fr pp pub r hp, e5387 fr pp pub r hp, hp, one_mul]
    have hE := bfE_ge _ _ _ hB hpl hld
    generalize bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) = e at *
    obtain ⟨h90, h91⟩ := hpb
    have hY : 0 ≤ e % 4294967296 := Int.emod_nonneg _ (by norm_num)
    have a1 := sum_lo8 _ hY
    have a2 := sum_b8 _ hY
    have a3 := sum_c8 _ hY
    have a4 := sum_d8 _ hY
    rw [a1, a2]
    clear a1 a2 a3 a4
    split_ifs <;> omega

theorem sat_bf_hi {T : Nat} (fr pp : Nat → Specie.Machines.ColBuilder.Row) (pub : Specie.Machines.ColBuilder.Row) (hp8 : ∀ r, pp r 8 = 0 ∨ pp r 8 = 1)
    (hB : 2 ≤ pub 160 + 65536 * pub 161) (hpl : 0 ≤ pub 162) (hld : 0 ≤ pub 163) (bf : Int)
    (hpb : pub 90 = bf % 65536 ∧ pub 91 = bf / 65536)
    (hbf : bf = min (max (bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163)) 2) 4294967295) :
    Specie.Lift.SatModP (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub) Specie.Machines.DerivedRanges.g_bf_hi := by
  refine Specie.Block.DerivRest.Structural.sat_rows _ _ (fun r _ => ?_)
  show Specie.Extracted.BaseFeeNext.ogc344 _ _ _ _ _ _ _ _ = 0
  have hpubT : (Specie.Machines.ConstructProbe.traceOfFree T fr pp pub).pub_ = pub := rfl
  simp only [Specie.Extracted.BaseFeeNext.ogc344, Specie.Block.DerivRest.Structural.mc_tr, Specie.Block.DerivRest.Structural.mp_tr, hpubT]
  rcases hp8 r with hp | hp
  · rw [hp]; ring
  · simp only [col5345, col5346, col5347, col5348, col5349, col5350, col5351, col5352, col5353, col5354, col5355, col5356, col5357, col5358, col5359, col5360, col5387, bit5345 fr pp pub r hp, bit5346 fr pp pub r hp, bit5347 fr pp pub r hp, bit5348 fr pp pub r hp, bit5349 fr pp pub r hp, bit5350 fr pp pub r hp, bit5351 fr pp pub r hp, bit5352 fr pp pub r hp, bit5353 fr pp pub r hp, bit5354 fr pp pub r hp, bit5355 fr pp pub r hp, bit5356 fr pp pub r hp, bit5357 fr pp pub r hp, bit5358 fr pp pub r hp, bit5359 fr pp pub r hp, bit5360 fr pp pub r hp, e5387 fr pp pub r hp, hp, one_mul]
    have hE := bfE_ge _ _ _ hB hpl hld
    generalize bfE (pub 160 + 65536 * pub 161) (pub 162) (pub 163) = e at *
    obtain ⟨h90, h91⟩ := hpb
    have hY : 0 ≤ e % 4294967296 := Int.emod_nonneg _ (by norm_num)
    have a1 := sum_lo8 _ hY
    have a2 := sum_b8 _ hY
    have a3 := sum_c8 _ hY
    have a4 := sum_d8 _ hY
    rw [a3, a4]
    clear a1 a2 a3 a4
    split_ifs <;> omega

end Specie.Block.BaseFeeAlg
