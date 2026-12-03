import numpy as np, sys
from scipy.integrate import solve_ivp
from model import Weight, Game
from strip_cusp import find_sc, hyp
from uniform_negC import window
rng=np.random.default_rng(41); n=bad=0; recs=[]
u=np.concatenate([np.geomspace(1e-9,1e-2,60),np.linspace(0.01,0.99,300),1-np.geomspace(1e-2,1e-9,60)]); XX,YY=np.meshgrid(u,u)
while n<150:
    g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0,0.5)
    Cmin=-1+(1-tau)*eta/rho
    if Cmin>=-tau: continue
    C=-tau+(Cmin+tau)*rng.uniform(0,0.4)        # weighted toward C close to -tau
    if not hyp(g,rho,eta,tau,C) or window(g,rho,eta,tau,C,600) is not None: continue   # only NEW coverage
    r=find_sc(g,rho,eta,tau,C)
    if r is None: continue
    n+=1; q0,a,p,s,ell=r["q0"],r["a"],r["p"],r["s"],r["ell"]
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g)
    with np.errstate(all="ignore"): G1=gm.g(XX,YY); G2=gm.g(YY,XX); X=gm.X(XX,YY)
    S=XX<=q0+a*(1-YY)**p; Sm=YY<=q0+a*(1-XX)**p; Sq=(XX<=ell)&(YY<=ell); W=~(S|Sm|Sq)
    e1=np.nanmax(G1[S]) if S.any() else -1.0; e2=np.nanmax(G2[S]) if S.any() else -1.0; e3=np.nanmin(X[W])
    if not S.any(): print("note: S below grid resolution",g,rho,eta,tau,C)
    if not (e1<0 and e2<0 and e3>0): bad+=1; print("VIOLATION",g,rho,eta,tau,C,r,e1,e2,e3)
    recs.append((g,rho,eta,tau,C,r["qstar"]))
print("configs",n,"violations",bad); sys.stdout.flush()
def lim(gm,p0,T=2e6):
    th=np.log(np.array(p0)/(1-np.array(p0)))
    sol=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-sol.y[:,-1])); return 1 if pe.min()>0.5 else 0
for g,rho,eta,tau,C,qs in recs[:5]:
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g); d=1e-5; lo,hi=1e-12,0.9999
    if not (lim(gm,(lo,1-d))==0 and lim(gm,(hi,1-d))==1): print("bracket?"); continue
    for _ in range(36):
        m=(lo+hi)/2
        if lim(gm,(m,1-d)): hi=m
        else: lo=m
    print("cfg g=%.3f rho=%.3f eta=%.3f tau=%.3f C=%.4f q*=%.4e separatrix at y=1-1e-5: x=%.4e"%(g,rho,eta,tau,C,qs,(lo+hi)/2)); sys.stdout.flush()
