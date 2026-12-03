"""Open problem 3'': sharpened (Gc) for -tau<C<0.  (Gc_N): for a partition 0=u_0<...<u_N=um,
 on each [ul,uh]:  |C| rho^g a^(g-1) uh^(g-1) (1-uh)^g
     > (1-a uh^2)^(g-1) [ tau (rho-(1+rho)ul)^+ + ( tau d1(ul)^+ + (1-2tau) d2(ul)^+ ) eta^(g-1) (uh/(1-uh))^(1-g) ]
 with d2(u)=(rho-eta)-(1+rho-eta)u, d1(u)=(rho-eta)-(1+rho-2eta)u  (= dQ2/dx, dQ1/dx at y=1-u).
(X*) and (Kc) as in uniform_mid.py."""
import numpy as np
from uniform_mid import Xs, Kc, hyp
def Gc_N(a,g,rho,eta,tau,C,N=16):
    um=rho/(1+rho); us=np.linspace(0,um,N+1)
    if a*um**2>=1: return False
    for ul,uh in zip(us[:-1],us[1:]):
        L=abs(C)*rho**g*a**(g-1)*uh**(g-1)*(1-uh)**g
        d2=max(0,(rho-eta)-(1+rho-eta)*ul); d1=max(0,(rho-eta)-(1+rho-2*eta)*ul)
        R=(1-a*uh**2)**(g-1)*(tau*max(0,rho-(1+rho)*ul)+(tau*d1+(1-2*tau)*d2)*eta**(g-1)*(uh/(1-uh))**(1-g))
        if not L>R: return False
    return True
def find2(g,rho,eta,tau,C,N=16):
    ellmax=1/(1+rho)*0.999; smin=None
    for s in np.geomspace(1e-14,0.5,400):
        if Xs(s,g,rho,eta,tau,C): smin=s; break
    if smin is None: return None
    for a in np.geomspace(1e-8,1/(1+rho)*0.999,200)[::-1]:
        if Gc_N(a,g,rho,eta,tau,C,N) and Kc(smin/ellmax,a,g,rho,eta,tau,C): return (a,smin,ellmax)
    return None
if __name__=="__main__":
    print("Cor 9.12 example:",find2(0.5,0.6,0.3,0.3,-0.1))
    from uniform_mid import find
    rng=np.random.default_rng(3); tot=f1=f2=0; A=[]
    for _ in range(40000):
        g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0.01,0.5); C=-tau*rng.uniform(0,1)
        if not hyp(g,rho,eta,tau,C): continue
        tot+=1; r1=find(g,rho,eta,tau,C) is not None; r2=find2(g,rho,eta,tau,C) is not None
        f1+=r1; f2+=r2; A.append((g,rho,eta,tau,C,r1,r2))
    A=np.array(A,float); print("admissible",tot,"old",f1,"%.3f"%(f1/tot),"new",f2,"%.3f"%(f2/tot), "new-but-not-old",int(((A[:,6]==1)&(A[:,5]==0)).sum()),"old-but-not-new",int(((A[:,6]==0)&(A[:,5]==1)).sum()))
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(A[:,col].min(),A[:,col].max(),6); idx=np.digitize(A[:,col],bins)
        print(name,["%.2f:%.2f->%.2f"%(bins[i-1],A[idx==i,5].mean(),A[idx==i,6].mean()) for i in range(1,6) if (idx==i).any()])
