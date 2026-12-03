# Negative controls for relabel: a box deleted, shrunk, duplicated, or moved to another gamma must break the filling; wrong labels must not be re-proved.
import numpy as np, subprocess, struct, relabel as K
rng=np.random.default_rng(7)
def go(name,lo,hi,code,tile,M='0.23'):
    a=['./relabel',name[3:5],M,'8','0','1',str(tile)]+[float(x).hex() for q in K.R[name] for x in q]
    r=subprocess.run(a,input=struct.pack('<qq',*lo.shape)+lo.tobytes()+hi.tobytes()+code.astype(np.int8).tobytes(),capture_output=True).stdout.decode().strip().split('\n')
    return r[-1]
for name in ('sh_UQ','sh_P1','sh_Q1','sh_L1','sh_T1','lo_C1'):
    z=np.load(K.W+name+'_leaves.npz'); lo,hi,c=z['lo'],z['hi'],z['code']; j=rng.integers(len(lo)); m=np.arange(len(lo))!=j
    h2=hi.copy(); h2[j,3]=.5*(lo[j,3]+hi[j,3]); o=np.r_[np.arange(len(lo)),j]
    print(name,'| untouched:',go(name,lo,hi,c,1).split('|')[-1],'| deleted:',go(name,lo[m],hi[m],c[m],1).split('|')[-1],'| shrunk:',go(name,lo,h2,c,1).split('|')[-1],'| duplicated:',go(name,lo[o],hi[o],c[o],1).split('|')[-1],flush=True)
    for a in (2,3,4,5):
        I=np.where(c==a)[0]
        if len(I)==0: continue
        I=rng.choice(I,min(300,len(I)),replace=False)
        for b in (5,1,6,2,4):
            if b==a or (name in('sh_UQ','sh_T1') and b in(1,6,4)) or (name=='lo_C1' and b==6): continue
            r=go(name,lo[I],hi[I],np.full(len(I),b),0); print('   %d boxes with label %d given label %d: %s'%(len(I),a,b,r.split('|')[1]),flush=True)
