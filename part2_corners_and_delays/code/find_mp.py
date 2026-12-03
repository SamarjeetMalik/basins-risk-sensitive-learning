"""Floor-free search for (p, a, s, ell) in Thm 9.13 (general form), in mpmath (no underflow)."""
from mpmath import mp, mpf, sqrt, log, exp
import numpy as np
mp.dps=40
def Qbar(s,rho,eta): return min(mpf(1),max(rho,1-2*(1-eta)*sqrt(s)+max(0,1+rho-2*eta)*s))
def Xs(s,g,rho,eta,tau,C):
    Q=Qbar(s,rho,eta); return abs(C)*g*rho**g*s**(g-1) < (1-g)*(rho-tau*eta**2)*Q**(g-2)+g*(1+rho-eta)*Q**(g-1)
def smin_mp(g,rho,eta,tau,C):
    lo,hi=mpf(-2000),log(mpf('0.5'))        # bisection on log s; Xs monotone in s
    if not Xs(exp(hi),g,rho,eta,tau,C): return None
    for _ in range(200):
        m=(lo+hi)/2
        if Xs(exp(m),g,rho,eta,tau,C): hi=m
        else: lo=m
    return exp(hi)
def Gc(a,p,g,rho,eta,tau,C,N):
    um=rho/(1+rho)
    d3=lambda u: rho-(1+rho)*u; d2=lambda u:(rho-eta)-(1+rho-eta)*u; d1=lambda u:(rho-eta)-(1+rho-2*eta)*u
    for j in range(1,N+1):
        ul=um*(j-1)/N; uh=um*j/N
        if a*uh**p>=1: return False
        L=abs(C)*rho**g*a**(g-1)*uh**((p-1)*(g-1))*(1-uh)**g
        R=(1-a*uh**p)**(g-1)*(tau*max(0,d3(ul))+(tau*max(0,d1(ul),d1(uh))+(1-2*tau)*max(0,d2(ul)))*(uh/(uh+eta*(1-uh)))**(1-g))
        if not L>R: return False
    return True
def Kc(x1,a,p,g,rho,eta,tau,C):
    if x1>=a: return False
    r=(x1/a)**(1/p)
    L=tau*(1-g)*rho*(rho*x1+r)**(g-2); R1=abs(C)*g*rho**g*(x1*(1-r))**(g-1)
    q=eta*(1-x1)*(1-r); P=tau*((1-g)*max(0,eta**2-rho)*q**(g-2)+g*max(0,2*eta-1-rho)*q**(g-1))
    return L-R1>P
def find_mp(g,rho,eta,tau,C,N=64,np_=40,na=120):
    g,rho,eta,tau,C=[mpf(float(v)) for v in (g,rho,eta,tau,C)]
    sm=smin_mp(g,rho,eta,tau,C)
    if sm is None: return None
    ell=1/(1+rho)*mpf('0.9999'); x1=sm/ell; pmax=(2-g)/(1-g)
    amax=1/(1+rho)*mpf('0.9999')
    if x1>=amax: return None
    for p in [1+(min(pmax,60)-1)*mpf(k)/np_ for k in range(1,np_)]:
        # Kc holds for a above a threshold (Kc easier with larger a); find smallest such a by bisection in log a
        if not Kc(x1,amax,p,g,rho,eta,tau,C): continue
        lo,hi=log(x1),log(amax)
        for _ in range(80):
            m=(lo+hi)/2
            if Kc(x1,exp(m),p,g,rho,eta,tau,C): hi=m
            else: lo=m
        a=exp(hi)*(1+mpf(10)**-12)
        if Gc(a,p,g,rho,eta,tau,C,N): return (float(p),a,sm,ell)
    return None
if __name__=="__main__":
    import sys
    A=np.load("../logs/uniform_mid3_sample.npy"); cov=np.load("../logs/uniform_mid4_cov.npy")
    F=A[cov==0]; res=[]
    for k,row in enumerate(F):
        r=find_mp(*row[:5]); res.append(r is not None)
        if k%100==0: print(k, sum(res)); sys.stdout.flush()
    res=np.array(res); print("failures",len(F),"rescued",res.sum())
    U=F[~res]; np.save("../logs/mid5_unresolved.npy",U)
    print("unresolved",len(U)," -> total coverage %.4f"%(1-len(U)/len(A)))
    if len(U):
        print("gamma med %.3f  |C|/tau med %.3f  tau med %.3f  eta med %.3f rho med %.3f"%(np.median(U[:,0]),np.median(-U[:,4]/U[:,3]),np.median(U[:,3]),np.median(U[:,2]),np.median(U[:,1])))
        print(U[:10,:5])
