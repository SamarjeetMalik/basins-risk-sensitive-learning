"""Open problem 3': explicit (hand-checkable) conditions for Assumption H when -tau<C<0.
L = S U sigma(S) U (0,ell]^2,  S={x <= a u^2}, u=1-y.
 (Gc) at u=um=rho/(1+rho):  |C| rho^g a^(g-1) um^(g-1) (1-um)^g
          > (1-a um^2)^(g-1) [ tau rho + (1-tau)(rho-eta)^+ eta^(g-1) (1-um)^(g-1) um^(1-g) ]
 (X*)  |C| g rho^g s^(g-1) < (1-g)(rho-tau eta^2) Qb^(g-2) + g(1+rho-eta) Qb^(g-1)
 (Kc)  at x1=s/ell:  tau(1-g) rho (rho x1+sqrt(x1/a))^(g-2) > |C| g rho^g (x1(1-sqrt(x1/a)))^(g-1)
 side: a < 1/(1+rho), ell < 1/(1+rho), x1 < a.
Hypotheses: 0<g<1, tau>0, -tau<C<0, eta>0, rho>=eta^2, 1+rho>=2eta, g11>0."""
import numpy as np
def Qbar(s,rho,eta): return min(1.0,max(rho,1-2*(1-eta)*np.sqrt(s)+max(0,1+rho-2*eta)*s))
def Gc(a,g,rho,eta,tau,C):
    um=rho/(1+rho)
    if a*um**2>=1: return False
    L=abs(C)*rho**g*a**(g-1)*um**(g-1)*(1-um)**g
    R=(1-a*um**2)**(g-1)*(tau*rho+(1-tau)*max(0,rho-eta)*eta**(g-1)*(1-um)**(g-1)*um**(1-g))
    return L>R
def Xs(s,g,rho,eta,tau,C):
    Q=Qbar(s,rho,eta); return abs(C)*g*rho**g*s**(g-1) < (1-g)*(rho-tau*eta**2)*Q**(g-2)+g*(1+rho-eta)*Q**(g-1)
def Kc(x1,a,g,rho,eta,tau,C):
    if x1>=a: return False
    return tau*(1-g)*rho*(rho*x1+np.sqrt(x1/a))**(g-2) > abs(C)*g*rho**g*(x1*(1-np.sqrt(x1/a)))**(g-1)
def hyp(g,rho,eta,tau,C):
    return 0<g<1 and tau>0 and -tau<C<0 and eta>0 and rho>=eta**2 and 1+rho>=2*eta and rho*(1+C)>(1-tau)*eta
def find(g,rho,eta,tau,C):
    """search a, s, ell; returns (a,s,ell) or None"""
    ellmax=1/(1+rho)*0.999
    smin=None
    for s in np.geomspace(1e-14,0.5,400):
        if Xs(s,g,rho,eta,tau,C): smin=s; break
    if smin is None: return None
    for a in np.geomspace(1e-8,1/(1+rho)*0.999,200)[::-1]:
        if not Gc(a,g,rho,eta,tau,C): continue
        x1=smin/ellmax
        if Kc(x1,a,g,rho,eta,tau,C): return (a,smin,ellmax)
    return None
if __name__=="__main__":
    print("Cor 9.12 example:",find(0.5,0.6,0.3,0.3,-0.1))
    rng=np.random.default_rng(3); tot=fe=0; A=[]
    for _ in range(40000):
        g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0.01,0.5)
        C=-tau*rng.uniform(0,1)
        if not hyp(g,rho,eta,tau,C): continue
        tot+=1; r=find(g,rho,eta,tau,C); fe+=r is not None; A.append((g,rho,eta,tau,C,r is not None))
    A=np.array(A,float); print("admissible",tot,"feasible",fe,"frac %.3f"%(fe/tot))
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(A[:,col].min(),A[:,col].max(),6); idx=np.digitize(A[:,col],bins)
        print(name,["%.2f:%.2f"%(bins[i-1],A[idx==i,5].mean()) for i in range(1,6) if (idx==i).any()])
    rel=-A[:,4]/A[:,3]; bins=np.linspace(0,1,6); idx=np.digitize(rel,bins)
    print("|C|/tau",["%.1f:%.2f"%(bins[i-1],A[idx==i,5].mean()) for i in range(1,6) if (idx==i).any()])
