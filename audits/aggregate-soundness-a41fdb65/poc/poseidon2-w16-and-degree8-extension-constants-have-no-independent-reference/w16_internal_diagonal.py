P=2130706433
D=[0x7EFFFFFF,0x00000001,0x00000002,0x3F800001,0x00000003,0x00000004,0x3F800000,0x7EFFFFFE,0x7EFFFFFD,0x7E810001,0x6F200001,0x7EFFFF82,0x007F0000,0x0FE00000,0x07F00000,0x0000007F]
inv=lambda a:pow(a%P,P-2,P)
claim=[-2,1,2,inv(2),3,4,-inv(2),-3,-4,inv(2**8),inv(8),inv(2**24),-inv(2**8),-inv(8),-inv(16),-inv(2**24)]
claim=[c%P for c in claim]
print("diag matches claimed list:", D==claim, [i for i in range(16) if D[i]!=claim[i]])
print("distinct:",len(set(D))==16, "nonzero:",all(D))
n=16
M=[[(1 if i!=j else 1+D[i])%P for j in range(n)] for i in range(n)]
def rank(A):
    A=[r[:] for r in A];r=0
    for c in range(len(A[0])):
        piv=next((i for i in range(r,len(A)) if A[i][c]),None)
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r];iv=inv(A[r][c])
        A[r]=[x*iv%P for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                f=A[i][c];A[i]=[(x-f*y)%P for x,y in zip(A[i],A[r])]
        r+=1
    return r
print("rank M_I:",rank(M))
# Krylov: minimal polynomial degree = rank of [v, Mv, ..., M^15 v] for random v (lower bound), check 16
import random
random.seed(1)
def mv(M,v): return [sum(a*b for a,b in zip(row,v))%P for row in M]
v=[random.randrange(P) for _ in range(n)];K=[v]
for _ in range(n-1): K.append(mv(M,K[-1]))
print("Krylov rank (min poly deg lower bound):",rank(K))
