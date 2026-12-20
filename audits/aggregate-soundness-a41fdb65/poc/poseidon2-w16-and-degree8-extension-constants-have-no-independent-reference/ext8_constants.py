# Checks the degree-8 KoalaBear binomial extension constants in
# prover/validity/vendor/plonky3/koala-bear/src/koala_bear.rs:90-103 from first principles.
P=2130706433
print('W=3 is a quadratic non-residue (x^8-3 irreducible since p = 1 mod 8):', pow(3,(P-1)//2,P)!=1)
print('DTH_ROOT == 3^((p-1)/8):', pow(3,(P-1)//8,P)==1748172362)
def order2(a):
  assert pow(a,2**24,P)==1
  k=0
  while pow(a,2**k,P)!=1: k+=1
  return k
c1,c2,c3=1759267465,777715144,2116357526
print('TWO_ADIC_EXTENSION_GENERATORS orders: 2^%d 2^%d 2^%d (expect 25 26 27)'%(1+order2(3*c1*c1%P),2+order2(pow(c2,4,P)*27%P),3+order2(pow(c3,8,P)*pow(3,7,P)%P)))
