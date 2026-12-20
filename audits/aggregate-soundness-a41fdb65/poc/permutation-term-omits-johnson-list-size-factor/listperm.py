import importlib.util
from math import log2
spec = importlib.util.spec_from_file_location("sc", "/workspace/targets/specie/specie/docs/security/soundness-calc.py")
sc = importlib.util.module_from_spec(spec); spec.loader.exec_module(sc)
def L(m,rho=1/16): return (m+0.5)/rho**0.5
for lr,C in ((19,23),(18,23),(17,23),(15,23),(19,21),(17,21),(19,26),(19,27)):
    perm=sc.permutation_term(lr,C,64)
    best=None
    for m in [3,4,6,8,12,16,24,32,48,64,100,150,200,300,500,1000,2000,5000,10000,20000,43440,100000]:
        q,f=sc.folding_and_query(4,59,22,lr+4,2,5,m,7,2,8)
        p=perm-log2(L(m))
        s=min(q,f,p)
        if best is None or s>best[0]: best=(round(s,2),m,round(q,2),round(f,2),round(p,2))
    print(f"2^{lr} C={C}: perm={perm:.2f}  best min(q,f,perm-log2 L) = {best}")
