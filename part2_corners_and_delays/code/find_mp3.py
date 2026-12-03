"""3^5: (Kc) with the k=2 lever and a partition in x.
In the cusp {x<=x1, u<(x/a)^(1/p)}:  X/g >= k3(x) + k2(x) - B(x) - P,
 k3(x)=tau(1-g)rho (rho x + r(x))^(g-2),     r(x)=(x/a)^(1/p)
 k2(x)=(1-2tau)(1-g)rho (rho x + r(x) + eta)^(g-2)    [Q2 <= rho x + u + eta]
 B(x) =|C| g rho^g (x(1-r(x)))^(g-1)
 P    = tau[(1-g)(eta^2-rho)^+ q1^(g-2) + g(2eta-1-rho)^+ q1^(g-1)], q1 = eta(1-x1)(1-r1)
(Kc*): with 0<x^(0)<x^(1)<...<x^(M)=x1:
  piece 0 (0,x^(0)]: (k3-B)(x^(0)) + k2(x^(0)) > P      [k3-B decreasing (ratio argument), k2 decreasing]
  piece i [x^(i-1),x^(i)]: k3(x^(i)) + k2(x^(i)) > B_up + P,
        B_up = |C| g rho^g (x^(i-1)(1-r(x^(i))))^(g-1)."""
from mpmath import mp, mpf, log, exp
import numpy as np, sys
import find_mp as F
def Kc_star(x1,a,p,g,rho,eta,tau,C,M=40):
    if x1>=a: return False
    r=lambda x:(x/a)**(1/p)
    k3=lambda x: tau*(1-g)*rho*(rho*x+r(x))**(g-2)
    k2=lambda x: (1-2*tau)*(1-g)*rho*(rho*x+r(x)+eta)**(g-2)
    B=lambda x: abs(C)*g*rho**g*(x*(1-r(x)))**(g-1)
    q=eta*(1-x1)*(1-r(x1)); P=tau*((1-g)*max(0,eta**2-rho)*q**(g-2)+g*max(0,2*eta-1-rho)*q**(g-1))
    xs=[x1*mpf(10)**(-8+8*mpf(i)/M) for i in range(M+1)]       # log-spaced from x1*1e-8 to x1
    x0=xs[0]
    if not (k3(x0)>B(x0) and (k3(x0)-B(x0))+k2(x0)>P): return False
    for xl,xh in zip(xs[:-1],xs[1:]):
        Bup=abs(C)*g*rho**g*(xl*(1-r(xh)))**(g-1)
        if not (k3(xh)+k2(xh)>Bup+P): return False
    return True
def find_mp3(g,rho,eta,tau,C,N=64,np_=40):
    mp.dps=40
    g,rho,eta,tau,C=[mpf(float(v)) for v in (g,rho,eta,tau,C)]
    sm=F.smin_mp(g,rho,eta,tau,C)
    if sm is None: return None
    s=sm*(1+mpf(10)**-6); ell=1/(1+rho)*mpf('0.9999'); x1=s/ell; pmax=(2-g)/(1-g); amax=1/(1+rho)*mpf('0.9999')
    if x1>=amax: return None
    for p in [1+(min(pmax,60)-1)*mpf(k)/np_ for k in range(1,np_)]:
        # largest a allowed by Gc (Gc easier for smaller a): bisection on log a
        if not F.Gc(x1*(1+mpf(10)**-9),p,g,rho,eta,tau,C,N): continue
        lo,hi=log(x1*(1+mpf(10)**-9)),log(amax)
        if F.Gc(amax,p,g,rho,eta,tau,C,N): lo=hi
        else:
            for _ in range(100):
                m=(lo+hi)/2
                if F.Gc(exp(m),p,g,rho,eta,tau,C,N): lo=m
                else: hi=m
        a=exp(lo)*(1-mpf(10)**-6)
        if a<=x1: continue
        if Kc_star(x1,a,p,g,rho,eta,tau,C):
            mp.dps=80
            ok=F.Xs(s,g,rho,eta,tau,C) and F.Gc(a,p,g,rho,eta,tau,C,N) and Kc_star(x1,a,p,g,rho,eta,tau,C)
            mp.dps=40
            if ok: return (float(p),a,s,ell)
    return None
if __name__=="__main__":
    U=np.load("../logs/mid6_unresolved.npy"); res=[]
    for k,row in enumerate(U):
        r=find_mp3(*row[:5]); res.append(r is not None)
        print(k,"g=%.3f rho=%.3f eta=%.3f tau=%.4f C=%.5f"%tuple(row[:5]), "OK" if r else "--", ("p=%.2f a=%.3g"%(r[0],float(r[1])) if r else "")); sys.stdout.flush()
    res=np.array(res); print("rescued",res.sum(),"of",len(U)); np.save("../logs/mid7_unresolved.npy",U[~res])
