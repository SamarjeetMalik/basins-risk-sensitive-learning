# Streams saved boxes into ./relabel.  usage: relabel.py THREADS MAXCHECK SEED NAME...  (names without sh_/lo_ prefix, or 'small', 'H')
import sys, os, zipfile, struct, subprocess, numpy as np, time
from numpy.lib import format as F
W='/HOME/Downloads/Projects/CPT-fixes/ec2027/sharp/as_run/runs/'
HERE=os.path.dirname(os.path.abspath(__file__))
st=lambda x:abs(x)*2.0**-52+5e-324
u5=0.2+st(0.2); d5=0.2-st(0.2); v24=1/24+st(1/24); vz=1/4.7+st(1/4.7)
GH=[0.0,0.01,0.03,0.05,0.08,0.12,0.16,0.2,0.25,0.3,0.35,0.4,0.44,0.47]; GB=[0.47,0.48,0.49,0.5]
g=(0,.47); t=(0,.5); e=(0,3.163); o=(0,1)
R={}                                                          # expected starting boxes, typed from the paper's text
R['sh_T1']=[(0,.5),t,(.08,1),(0,.1),o]; R['sh_T2']=[(0,.5),t,(0,.08),(0,.1),(0,7)]
R['sh_SR']=[g,t,e,o,(0,v24)]; R['sh_SZ']=[g,t,e,o,(0,vz)]; R['sh_UQ']=[g,t,e,o,(0,24)]
for v in '12':
    R['sh_P'+v]=[g,t,e,(0,u5),(0,4.7),o,o]; R['sh_Q'+v]=[g,t,e,o,(0,u5),(0,4.7),o]; R['sh_L'+v]=[g,t,o,(d5,1),o,o,o]
    for i in range(13): R['sh_H%s_%02d'%(v,i)]=[(GH[i],GH[i+1]),t,(d5,1),(.1,1),o,o,o]
    for i in range(3): R['lo_B%s_%d'%(v,i)]=[(GB[i],GB[i+1]),(.1,.5),(.08,1),(.1,.5),o,o,o]
    R['lo_C'+v]=[(.47,.5),(.1,.5),(0,.08),(.1,.5),(0,6.4),o,o]
assert len(R)==45
have=sorted(f[:-11] for f in os.listdir(W) if f.endswith('_leaves.npz')); assert have==sorted(R), set(have)^set(R)
def hdr(f):
    v=F.read_magic(f); return F.read_array_header_1_0(f) if v==(1,0) else F.read_array_header_2_0(f)
def run(name,thr,mc,seed,out):
    z=zipfile.ZipFile(W+name+'_leaves.npz'); fl=z.open('lo.npy'); fh=z.open('hi.npy'); fc=z.open('code.npy')
    (sh,fo,dt),(sh2,fo2,dt2),(sc,fo3,dt3)=hdr(fl),hdr(fh),hdr(fc); assert sh==sh2 and not fo and not fo2 and dt==dt2==np.dtype('<f8') and dt3==np.dtype('i1') and sc==(sh[0],) and sh[1]==len(R[name])
    case=name[3:5]; a=[os.path.join(HERE,'relabel'),case,'0.23',str(thr),str(mc),str(seed),'1']+[float(x).hex() for q in R[name] for x in q]
    p=subprocess.Popen(a,stdin=subprocess.PIPE,stdout=subprocess.PIPE); p.stdin.write(struct.pack('<qq',sh[0],sh[1]))
    for f in (fl,fh,fc):
        while True:
            b=f.read(1<<24)
            if not b: break
            p.stdin.write(b)
    p.stdin.close(); r=p.stdout.read().decode().strip(); p.wait()
    print(name,r,'rc',p.returncode,flush=True)
if __name__=='__main__':
    thr,mc,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); L=sys.argv[4:]
    if L==['small']: L=[n for n in R if n[3]!='H']
    if L==['H']: L=sorted((n for n in R if n[3]=='H'),key=lambda n:(n[6:],n))[::-1]
    for n in L: run(n,thr,mc,seed,None)
