"""Floor-free search with explicit margins: s = smin(1+1e-6), a = a_Kc(1+1e-6); every hit re-verified at 80 digits."""
from mpmath import mp, mpf, log, exp
import numpy as np, sys
import find_mp as F
def find_mp2(g,rho,eta,tau,C,N=64,np_=40):
    mp.dps=40
    g,rho,eta,tau,C=[mpf(float(v)) for v in (g,rho,eta,tau,C)]
    sm=F.smin_mp(g,rho,eta,tau,C)
    if sm is None: return None
    s=sm*(1+mpf(10)**-6); ell=1/(1+rho)*mpf('0.9999'); x1=s/ell; pmax=(2-g)/(1-g); amax=1/(1+rho)*mpf('0.9999')
    if x1>=amax: return None
    for p in [1+(min(pmax,60)-1)*mpf(k)/np_ for k in range(1,np_)]:
        if not F.Kc(x1,amax,p,g,rho,eta,tau,C): continue
        lo,hi=log(x1),log(amax)
        for _ in range(100):
            m=(lo+hi)/2
            if F.Kc(x1,exp(m),p,g,rho,eta,tau,C): hi=m
            else: lo=m
        a=exp(hi)*(1+mpf(10)**-6)
        if a>=amax or not F.Gc(a,p,g,rho,eta,tau,C,N): continue
        mp.dps=80   # independent re-verification at higher precision, same numbers
        ok=F.Xs(s,g,rho,eta,tau,C) and F.Kc(x1,a,p,g,rho,eta,tau,C) and F.Gc(a,p,g,rho,eta,tau,C,N)
        mp.dps=40
        if ok: return (float(p),a,s,ell)
    return None
if __name__=="__main__":
    A=np.load("../logs/uniform_mid3_sample.npy"); cov=np.load("../logs/uniform_mid4_cov.npy")
    Fl=A[cov==0]; res=[]
    for k,row in enumerate(Fl):
        res.append(find_mp2(*row[:5]) is not None)
        if k%100==0: print(k,sum(res)); sys.stdout.flush()
    res=np.array(res); U=Fl[~res]; np.save("../logs/mid6_unresolved.npy",U)
    print("failures",len(Fl),"rescued (with margins, 80-digit verified)",res.sum(),"unresolved",len(U),"-> total coverage %.4f"%(1-len(U)/len(A)))
    print("unresolved: gamma>0.77:",(U[:,0]>0.77).sum(),"tau<0.07:",(U[:,3]<0.07).sum(),"eta<0.2:",(U[:,2]<0.2).sum(), "max tau %.3f max eta %.3f"%(U[:,3].max(),U[:,2].max()))
