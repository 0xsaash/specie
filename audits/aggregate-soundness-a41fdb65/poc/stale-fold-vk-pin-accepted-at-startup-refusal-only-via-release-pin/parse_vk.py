import struct,sys
b=open(sys.argv[1],'rb').read()
p=0
def u64():
    global p; v=struct.unpack_from('<Q',b,p)[0]; p+=8; return v
def u32():
    global p; v=struct.unpack_from('<I',b,p)[0]; p+=4; return v
def u8():
    global p; v=b[p]; p+=1; return v
h=u64(); print('cap_height',h); p+= (1<<h)*32; print('digest',b[p:p+32].hex()); p+=32
def fricfg():
    r=dict(rate=u64(),cap=u64(),queries=u64(),pow=u32()); t=u8()
    if t==0: n=u64(); r['red']=('fixed',[u64() for _ in range(n)])
    elif t==1: r['red']=('const',u64(),u64())
    else:
        f=u8(); r['red']=('min',u64() if f else None)
    return r
cfg=dict(num_wires=u64(),routed=u64(),consts=u64(),sec=u64(),challenges=u64(),maxq=u64(),base_arith=u8(),zk=u8())
cfg['fri']=fricfg(); print('config',cfg)
fp=dict(cfg=fricfg()); n=u64(); fp['arity']=[u64() for _ in range(n)]; fp['degree_bits']=u64(); fp['hiding']=u8(); print('fri_params',fp)
n=u64(); si=[u64() for _ in range(n)]; g=u64(); groups=[(u64(),u64()) for _ in range(g)]
print('selectors',len(si),groups)
print('qdf',u64(),'num_gate_constraints',u64(),'num_constants',u64(),'num_pis',u64())
k=u64(); p+=4*k; print('k_is',k)
print('partial_products',u64(),'lookup_polys',u64(),'lookup_sel',u64()); nl=u64(); print('luts',nl)
ng=u64(); print('num gates',ng)
names=['Arithmetic','ArithExt','BaseSum2','Constant','CosetInterp','Exponentiation','Lookup','LookupTable','MulExt','Noop','PoseidonMds','Poseidon','PublicInput','RandomAccess','ReducingExt','Reducing','P2BabyBear','P2KoalaBear','AddMany','ApplyMat4','P2InternalPerm','ArithSubext','MulSubext']
print('remaining bytes after count',len(b)-p)
print(b[p:].hex())
