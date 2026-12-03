"""Open problem 3''': Thm 9.13 without rho>=eta^2 and 1+rho>=2eta, with sharper Q2 lower bound.
Hypotheses: 0<g<1, tau>0, -tau<C<0, 0<eta<=1, tau*eta^2<=rho, g11>0.
 (Gc'_j): |C| rho^g a^(g-1) uh^(g-1) (1-uh)^g >
          (1-a uh^2)^(g-1) [ tau d3(ul)^+ + (tau max(d1(ul),d1(uh))^+ + (1-2tau) d2(ul)^+) (uh/(uh+eta(1-uh)))^(1-g) ]
 (X*) as before.
 (Kc'): LHS(x1) - RHS1(x1) > Pbar,  LHS = tau(1-g)rho(rho x1+sqrt(x1/a))^(g-2), RHS1 = |C| g rho^g (x1(1-sqrt(x1/a)))^(g-1),
        Pbar = tau[(1-g)(eta^2-rho)^+ q^(g-2) + g(2eta-1-rho)^+ q^(g-1)],  q = eta(1-x1)(1-sqrt(x1/a))."""
import numpy as np
from uniform_mid import Xs
def hyp3(g,rho,eta,tau,C):
    return 0<g<1 and tau>0 and -tau<C<0 and 0<eta<=1 and tau*eta**2<=rho and rho*(1+C)>(1-tau)*eta
def Gc3(a,g,rho,eta,tau,C,N=16):
    um=rho/(1+rho); us=np.linspace(0,um,N+1)
    d3=lambda u: rho-(1+rho)*u; d2=lambda u:(rho-eta)-(1+rho-eta)*u; d1=lambda u:(rho-eta)-(1+rho-2*eta)*u
    for ul,uh in zip(us[:-1],us[1:]):
        L=abs(C)*rho**g*a**(g-1)*uh**(g-1)*(1-uh)**g
        R=(1-a*uh**2)**(g-1)*(tau*max(0,d3(ul))+(tau*max(0,d1(ul),d1(uh))+(1-2*tau)*max(0,d2(ul)))*(uh/(uh+eta*(1-uh)))**(1-g))
        if not L>R: return False
    return True
def Kc3(x1,a,g,rho,eta,tau,C):
    if x1>=a: return False
    r=np.sqrt(x1/a)
    L=tau*(1-g)*rho*(rho*x1+r)**(g-2); R1=abs(C)*g*rho**g*(x1*(1-r))**(g-1)
    q=eta*(1-x1)*(1-r); P=tau*((1-g)*max(0,eta**2-rho)*q**(g-2)+g*max(0,2*eta-1-rho)*q**(g-1))
    return L>R1 and L-R1>P
def find3(g,rho,eta,tau,C,N=16):
    ellmax=1/(1+rho)*0.999; smin=None
    for s in np.geomspace(1e-14,0.5,400):
        if Xs(s,g,rho,eta,tau,C): smin=s; break
    if smin is None: return None
    for a in np.geomspace(1e-8,1/(1+rho)*0.999,200)[::-1]:
        if Gc3(a,g,rho,eta,tau,C,N) and Kc3(smin/ellmax,a,g,rho,eta,tau,C): return (a,smin,ellmax)
    return None
if __name__=="__main__":
    from uniform_mid import hyp as hyp_old
    from uniform_mid2 import find2
    print("Cor 9.12 ex:",find3(0.5,0.6,0.3,0.3,-0.1))
    rng=np.random.default_rng(3); tot=0; A=[]
    for _ in range(40000):
        g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0.01,0.5); C=-tau*rng.uniform(0,1)
        if not hyp3(g,rho,eta,tau,C): continue
        tot+=1; old=hyp_old(g,rho,eta,tau,C) and find2(g,rho,eta,tau,C) is not None; new=find3(g,rho,eta,tau,C) is not None
        A.append((g,rho,eta,tau,C,old,new,hyp_old(g,rho,eta,tau,C)))
    A=np.array(A,float); print("admissible(new hyp)",tot,"old-hyp",int(A[:,7].sum()),"covered old",int(A[:,5].sum()),"covered new",int(A[:,6].sum()),"frac new %.3f"%A[:,6].mean(),"lost",int(((A[:,5]==1)&(A[:,6]==0)).sum()))
    print("within old hyp: old %.3f new %.3f"%(A[A[:,7]==1,5].mean(),A[A[:,7]==1,6].mean()), " outside old hyp: new %.3f"%A[A[:,7]==0,6].mean())
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(A[:,col].min(),A[:,col].max(),6); idx=np.digitize(A[:,col],bins)
        print(name,["%.2f:%.2f"%(bins[i-1],A[idx==i,6].mean()) for i in range(1,6) if (idx==i).any()])
    np.save("../logs/uniform_mid3_sample.npy",A)
