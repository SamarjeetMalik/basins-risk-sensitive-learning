"""Thm 9.13 with a free cusp exponent p, 1<p<(2-g)/(1-g):  S={x <= a u^p}.
 (Gc_j,p): |C| rho^g a^(g-1) uh^((p-1)(g-1)) (1-uh)^g >
           (1-a uh^p)^(g-1) [ tau d3(ul)^+ + (tau max(d1(ul),d1(uh))^+ + (1-2tau) d2(ul)^+) (uh/(uh+eta(1-uh)))^(1-g) ]
 (Kc_p):   r=(x1/a)^(1/p);  L=tau(1-g)rho(rho x1 + r)^(g-2),  R1=|C| g rho^g (x1(1-r))^(g-1),
           q=eta(1-x1)(1-r),  P=tau[(1-g)(eta^2-rho)^+ q^(g-2) + g(2eta-1-rho)^+ q^(g-1)];  need L-R1>P, x1<a.
 (X*) unchanged.  p=2 reproduces uniform_mid3."""
import numpy as np
from uniform_mid import Xs
from uniform_mid3 import hyp3
def Gc4(a,p,g,rho,eta,tau,C,N=16):
    um=rho/(1+rho); us=np.linspace(0,um,N+1)
    d3=lambda u: rho-(1+rho)*u; d2=lambda u:(rho-eta)-(1+rho-eta)*u; d1=lambda u:(rho-eta)-(1+rho-2*eta)*u
    for ul,uh in zip(us[:-1],us[1:]):
        if a*uh**p>=1: return False
        L=abs(C)*rho**g*a**(g-1)*uh**((p-1)*(g-1))*(1-uh)**g
        R=(1-a*uh**p)**(g-1)*(tau*max(0,d3(ul))+(tau*max(0,d1(ul),d1(uh))+(1-2*tau)*max(0,d2(ul)))*(uh/(uh+eta*(1-uh)))**(1-g))
        if not L>R: return False
    return True
def Kc4(x1,a,p,g,rho,eta,tau,C):
    if x1>=a: return False
    r=(x1/a)**(1/p)
    L=tau*(1-g)*rho*(rho*x1+r)**(g-2); R1=abs(C)*g*rho**g*(x1*(1-r))**(g-1)
    q=eta*(1-x1)*(1-r); P=tau*((1-g)*max(0,eta**2-rho)*q**(g-2)+g*max(0,2*eta-1-rho)*q**(g-1))
    return L>R1 and L-R1>P
def find4(g,rho,eta,tau,C,N=16,ps=None):
    ellmax=1/(1+rho)*0.999; smin=None
    for s in np.geomspace(1e-16,0.5,500):
        if Xs(s,g,rho,eta,tau,C): smin=s; break
    if smin is None: return None
    pmax=(2-g)/(1-g)
    ps=ps or [p for p in [1.25,1.5,2,2.5,3,4,6,8,12,16,24] if p<pmax*0.999]+[pmax*0.98]
    x1=smin/ellmax
    for p in ps:
        for a in np.geomspace(1e-10,1/(1+rho)*0.999,160)[::-1]:
            if Gc4(a,p,g,rho,eta,tau,C,N) and Kc4(x1,a,p,g,rho,eta,tau,C): return (a,p,smin,ellmax)
    return None
if __name__=="__main__":
    A=np.load("../logs/uniform_mid3_sample.npy")
    out=[]
    for row in A:
        g,rho,eta,tau,C=row[:5]
        new=row[6]==1 or find4(g,rho,eta,tau,C) is not None
        out.append(new)
    out=np.array(out,float); print("admissible",len(A),"covered with p free %.4f (p=2 only: %.4f)"%(out.mean(),A[:,6].mean()))
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(A[:,col].min(),A[:,col].max(),6); idx=np.digitize(A[:,col],bins)
        print(name,["%.2f:%.2f"%(bins[i-1],out[idx==i].mean()) for i in range(1,6) if (idx==i).any()])
    rel=-A[:,4]/A[:,3]; bins=np.linspace(0,1,6); idx=np.digitize(rel,bins); print("|C|/tau",["%.1f:%.2f"%(bins[i-1],out[idx==i].mean()) for i in range(1,6) if (idx==i).any()])
    np.save("../logs/uniform_mid4_cov.npy",out)
