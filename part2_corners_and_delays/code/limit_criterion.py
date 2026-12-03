"""C->0- limit criterion (Prop 9.17): search p, alpha, sigma, ell, partition (N=64) satisfying (G0_j),(K0)."""
import numpy as np, sys
def crit(g,rho,eta,tau,N=64,npp=30):
    um=rho/(1+rho); us=np.linspace(0,um,N+1)
    R0=(1-g)*(rho-tau*eta**2)+g*(1+rho-eta)
    sig=(g*rho**g/R0)**(1/(1-g))*1.0001; ell=1/(1+rho)*0.9999
    d3=lambda u: rho-(1+rho)*u; d2=lambda u:(rho-eta)-(1+rho-eta)*u; d1=lambda u:(rho-eta)-(1+rho-2*eta)*u
    ul,uh=us[:-1],us[1:]
    B=tau*np.maximum(0,d3(ul))+(tau*np.maximum(0,np.maximum(d1(ul),d1(uh)))+(1-2*tau)*np.maximum(0,d2(ul)))*(uh/(uh+eta*(1-uh)))**(1-g)
    pmax=(2-g)/(1-g)
    for p in np.linspace(1.01,min(pmax*0.999,60),npp):
        # (G0): alpha^(g-1) > max_j B_j/(rho^g uh^((p-1)(g-1))(1-uh)^g)  => alpha < alpha_max
        need=np.max(B/(rho**g*uh**((p-1)*(g-1))*(1-uh)**g))
        if need<=0: amax=np.inf
        else: amax=need**(1/(g-1))*0.9999
        # (K0) easier for larger alpha (theta smaller): test at alpha=min(amax, big)
        alpha=min(amax,1e6)
        th=sig/(ell*alpha)
        if th>=1: continue
        q0=eta*(1-th**(1/p))
        L=tau*(1-g)*rho*th**((g-2)/p)-g*rho**g*(sig/ell)**(g-1)*(1-th**(1/p))**(g-1)
        P=tau*((1-g)*max(0,eta**2-rho)*q0**(g-2)+g*max(0,2*eta-1-rho)*q0**(g-1))
        if L>P: return p
    return None
if __name__=="__main__":
    rng=np.random.default_rng(5); n=0; ok=[]; X=[]
    while n<6000:
        g=rng.uniform(0.05,0.98); rho=rng.uniform(0.02,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0.005,0.5)
        if not rho>(1-tau)*eta: continue
        n+=1; r=crit(g,rho,eta,tau); ok.append(r is not None); X.append((g,rho,eta,tau))
    ok=np.array(ok); X=np.array(X); print("limit criterion satisfiable: %.4f of %d"%(ok.mean(),n))
    for name,col in [("gamma",0),("rho",1),("eta",2),("tau",3)]:
        bins=np.linspace(X[:,col].min(),X[:,col].max(),6); idx=np.digitize(X[:,col],bins)
        print(name,["%.2f:%.3f"%(bins[i-1],ok[idx==i].mean()) for i in range(1,6) if (idx==i).any()])
    F=X[~ok]; print("fails:",len(F)); print(F[:10])
    if len(F): print("failure stats: max tau %.4f, #eta>=0.2: %d, #gamma>0.79: %d"%(F[:,3].max(),(F[:,2]>=0.2).sum(),(F[:,0]>0.79).sum()))
