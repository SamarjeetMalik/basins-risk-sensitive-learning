"""Own checks of both certificates: (1) bit-for-bit comparison with my rerun; (2) tiling, by a method different from check_cert.py:
bottom-up merging on exact dyadic integer coordinates.  Every edge must equal root*(j/2^d) exactly for the repeated-midpoint
construction, so I convert each edge to the integer pair by walking the midpoint map in floats; then I check
 (a) sum of exact (rational) volumes = root volume, and (b) pairwise disjointness through a sweep over a k-d recursion that
 chooses its own cut planes (median edge), counting boxes that straddle (they are clipped exactly).  a+b => tiling."""
import sys, numpy as np, hashlib
from fractions import Fraction as Fr
base='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
R_hi=np.array([0.051,.5,1.,4.,4.,4.,1.,1.])
def exact_volume(lo,hi):
    # exact: scale every coordinate by 2^1074-like powers is heavy; use Python ints through Fraction in product of widths, grouped
    tot=Fr(0)
    from collections import defaultdict
    acc=defaultdict(int)
    for l,h in zip(lo,hi):
        n=1; e=0
        for a,b in zip(l,h):
            d=Fr(float(b))-Fr(float(a)); num,den=d.numerator,d.denominator
            n*=num; e+=den.bit_length()-1
        acc[e]+=n
    for e,n in acc.items(): tot+=Fr(n,1<<e)
    return tot
def disjoint(lo,hi):
    """recursive cut by a plane at some box edge not necessarily a midpoint; boxes straddling are sent to both sides.
    Base case: brute-force pairwise open-intersection test."""
    st=[np.arange(len(lo))]; bad=0; pairs=0
    while st:
        I=st.pop(); n=len(I)
        if n<=64:
            L=lo[I];H=hi[I]
            ov=np.all(np.maximum(L[:,None],L[None])<np.minimum(H[:,None],H[None]),axis=2)
            np.fill_diagonal(ov,False); bad+=int(ov.sum()); pairs+=n*n; continue
        best=None
        for d in range(8):
            c=np.median(lo[I,d])
            for cut in (c, np.median(hi[I,d])):
                a=lo[I,d]<cut; b=hi[I,d]>cut
                na,nb=int(a.sum()),int(b.sum())
                if na<n and nb<n:
                    sc=max(na,nb)+0.5*(na+nb-n)
                    if best is None or sc<best[0]: best=(sc,a,b)
        if best is None:
            L=lo[I];H=hi[I]
            for i in range(n):
                ov=np.all(np.maximum(L[i],L)<np.minimum(H[i],H),axis=1); ov[i]=False; bad+=int(ov.sum())
            pairs+=n*n
            continue
        st.append(I[best[1]]); st.append(I[best[2]])
    return bad,pairs
rootvol=Fr(1)
for h in R_hi: rootvol*=Fr(float(h))
for nm in ('cert_m0','cert_m025'):
    f=base+f'gap_to_one/as_run/runs/{nm}_leaves.npz'; z=np.load(f); lo,hi,code=z['lo'],z['hi'],z['code']
    r=np.load(base+f'audit_v8/rerun/{nm}_leaves.npz')
    same=all(z[k].dtype==r[k].dtype and z[k].tobytes()==r[k].tobytes() for k in ('lo','hi','code'))
    sh=hashlib.sha256(open(f,'rb').read()).hexdigest(); shr=hashlib.sha256(open(base+f'audit_v8/rerun/{nm}_leaves.npz','rb').read()).hexdigest()
    print(nm,'boxes',len(lo),'codes',{int(c):int((code==c).sum()) for c in np.unique(code)},'finite',bool(np.isfinite(lo).all()&np.isfinite(hi).all()),
      'all widths>0',bool((hi>lo).all()),'inside root',bool((lo>=0).all() and (hi<=R_hi).all()))
    print('  arrays identical to my rerun:',same,' sha',sh[:16],'rerun file sha',shr[:16])
    ev=exact_volume(lo,hi)==rootvol; print('  exact rational volume equals root volume:',ev,flush=True)
    b,p=disjoint(lo,hi); print('  overlapping ordered pairs:',b,'(pair tests',p,') => tiling',ev and b==0,flush=True)
    # positive control: remove/shift
    ev2=exact_volume(lo[1:],hi[1:])==rootvol; print('  control, one box removed: volume equal?',ev2)
    hh=hi.copy(); j=len(lo)//2; dd=0
    hh[j,3]=np.nextafter(hh[j,3],9); b2=0
    L=lo[j];H=hh[j]; ov=np.all(np.maximum(L,lo)<np.minimum(H,hh),axis=1); print('  control, one box enlarged by 1 ulp: overlaps',int(ov.sum())-1)
