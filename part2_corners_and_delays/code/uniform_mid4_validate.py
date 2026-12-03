import numpy as np, sys
from scipy.integrate import solve_ivp
from model import Weight, Game
from uniform_mid4 import find4
from uniform_mid3 import hyp3
from uniform_mid2 import find2
from uniform_mid import hyp as hyp_old
rng=np.random.default_rng(31); n=bad=0; recs=[]
u=np.concatenate([np.geomspace(1e-9,1e-2,60),np.linspace(0.01,0.99,300),1-np.geomspace(1e-2,1e-9,60)]); XX,YY=np.meshgrid(u,u)
while n<150:
    g=rng.uniform(0.05,0.98); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0.005,0.5); C=-tau*rng.uniform(0,1)
    if not hyp3(g,rho,eta,tau,C): continue
    if hyp_old(g,rho,eta,tau,C) and find2(g,rho,eta,tau,C) is not None: continue   # only NEW coverage
    r=find4(g,rho,eta,tau,C)
    if r is None: continue
    a,p,s,ell=r; n+=1
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g)
    with np.errstate(all="ignore"):
        G1=gm.g(XX,YY); G2=gm.g(YY,XX); X=gm.X(XX,YY)
    S=XX<=a*(1-YY)**p; Sm=YY<=a*(1-XX)**p; Sq=(XX<=ell)&(YY<=ell); W=~(S|Sm|Sq)
    e1=np.nanmax(G1[S]) if S.any() else -1; e2=np.nanmax(G2[S]) if S.any() else -1; e3=np.nanmin(X[W])
    if not (e1<0 and e2<0 and e3>0): bad+=1; print("VIOLATION",g,rho,eta,tau,C,r,e1,e2,e3); sys.stdout.flush()
    recs.append((g,rho,eta,tau,C,p,rho<eta**2 or 1+rho<2*eta))
print("configs",n,"violations",bad,"outside old hyp",sum(r[6] for r in recs),"p!=2",sum(r[5]!=2 for r in recs)); sys.stdout.flush()
def lim(gm,p0,T=6e5):
    th=np.log(np.array(p0)/(1-np.array(p0)))
    sol=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-sol.y[:,-1])); return 1 if pe.min()>0.5 else 0
for g,rho,eta,tau,C,p,o in recs[:5]:
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g); out=[]
    for d in [1e-3,1e-4]:
        lo,hi=1e-10,0.9999
        if not (lim(gm,(lo,1-d))==0 and lim(gm,(hi,1-d))==1): out.append("bracket?"); continue
        for _ in range(32):
            m=(lo+hi)/2
            if lim(gm,(m,1-d)): hi=m
            else: lo=m
        out.append("%.2e"%((lo+hi)/2))
    print("cfg g=%.3f rho=%.3f eta=%.3f tau=%.3f C=%.4f p=%.2f oldhyp-out=%s  separatrix x at y=1-1e-3,1e-4:"%(g,rho,eta,tau,C,p,o),out); sys.stdout.flush()
