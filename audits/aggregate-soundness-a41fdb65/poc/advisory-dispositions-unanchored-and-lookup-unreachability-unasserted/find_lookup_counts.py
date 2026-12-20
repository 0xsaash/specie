import sys,struct
for path in sys.argv[1:]:
    b=open(path,'rb').read()
    hits=[]
    for i in range(0,len(b)-40):
        pp,a,s,l,g=struct.unpack_from('<5Q',b,i)
        if 0<pp<64 and a==0 and s==0 and l==0 and 5<=g<=40:
            hits.append((i,pp,g))
    print(path,len(b),hits[:5])
