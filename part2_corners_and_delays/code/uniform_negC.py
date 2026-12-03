"""Open problem 2: explicit sufficient conditions for Assumption H when C<-tau (power weighting).
Drained set L={xy<=s}. Conditions (all explicit):
 (U)  C<-tau, rho(1+C)>(1-tau)eta, tau*eta^2<=rho, 0<eta
 (G*) |C+tau| rho^g eta^(1-g) y+^(2-g) (1-s/y+)^(1-g) > (1-tau)(rho-eta) s^(1-g)
 (X*) |C| g rho^g s^(g-1) < (1-g)(rho-tau eta^2) Qb^(g-2) + g(1+rho-eta) Qb^(g-1),
      Qb = max{rho, 1-2(1-eta)sqrt(s)+(1+rho-2eta)^+ s}
 y+ = min of 1/(1+rho-eta) and, if tau>0 and 1+rho-2eta>0, (1-eta)/(1+rho-2eta)."""
import numpy as np
def yplus(rho,eta,tau):
    ys=[1/(1+rho-eta)]
    if tau>0 and 1+rho-2*eta>0: ys.append((1-eta)/(1+rho-2*eta))
    return min(ys)
def G_ok(s,g,rho,eta,tau,C):
    yp=yplus(rho,eta,tau)
    if s>=yp: return False
    return abs(C+tau)*rho**g*eta**(1-g)*yp**(2-g)*(1-s/yp)**(1-g) > (1-tau)*(rho-eta)*s**(1-g)
def X_ok(s,g,rho,eta,tau,C):
    Qb=min(1.0,max(rho,1-2*(1-eta)*np.sqrt(s)+max(0,1+rho-2*eta)*s))
    return abs(C)*g*rho**g*s**(g-1) < (1-g)*(rho-tau*eta**2)*Qb**(g-2)+g*(1+rho-eta)*Qb**(g-1)
def hyp(g,rho,eta,tau,C):
    return C<-tau and rho*(1+C)>(1-tau)*eta and tau*eta**2<=rho and eta>0
def window(g,rho,eta,tau,C,n=4000):
    ss=np.geomspace(1e-12,0.999,n)
    ok=[s for s in ss if G_ok(s,g,rho,eta,tau,C) and X_ok(s,g,rho,eta,tau,C)]
    return (min(ok),max(ok)) if ok else None
if __name__=="__main__":
    print("Cor 9.5 example window:",window(0.5,0.6,0.3,0.1,-0.2))
    rng=np.random.default_rng(0); tot=fe=0; rows=[]
    for _ in range(20000):
        g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0,0.5)
        Cmin=-1+(1-tau)*eta/rho
        if Cmin>=-tau: continue
        C=rng.uniform(Cmin,-tau)
        if not hyp(g,rho,eta,tau,C): continue
        tot+=1; w=window(g,rho,eta,tau,C,600)
        if w: fe+=1
        rows.append((g,rho,eta,tau,C,w is not None))
    print("random admissible configs",tot,"feasible",fe, "frac %.3f"%(fe/tot))
    A=np.array([r[:5]+(r[5],) for r in rows],dtype=float)
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(A[:,col].min(),A[:,col].max(),6)
        idx=np.digitize(A[:,col],bins)
        print(name,[ "%.2f:%.2f"%(bins[i-1],A[idx==i,5].mean()) for i in range(1,6) if (idx==i).any()])
    rel=(A[:,4]+A[:,3])/( -1+(1-A[:,3])*A[:,2]/A[:,1] + A[:,3]) # position of C in (Cmin,-tau): 0 at -tau,1 at Cmin
    bins=np.linspace(0,1,6); idx=np.digitize(rel,bins); print("C position (0=-tau,1=Cmin)",["%.1f:%.2f"%(bins[i-1],A[idx==i,5].mean()) for i in range(1,6) if (idx==i).any()])
