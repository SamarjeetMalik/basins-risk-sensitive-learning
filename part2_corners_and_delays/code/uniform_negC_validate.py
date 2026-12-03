"""Validate the uniform C<-tau theorem on random feasible configs (grids + separatrix traces)."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from model import Weight, Game
from uniform_negC import window, hyp
def qstar(g,rho,eta,tau,C):
    Th=-rho**g*(C+tau)/((1-tau)*(rho-eta)); return eta/(Th**(-1/(1-g))-rho+eta)
rng=np.random.default_rng(7); n=0; bad=0; recs=[]
u=np.concatenate([np.geomspace(1e-7,1e-2,40),np.linspace(0.01,0.99,300),1-np.geomspace(1e-2,1e-7,40)]); XX,YY=np.meshgrid(u,u); P=XX*YY
while n<150:
    g=rng.uniform(0.05,0.95); rho=rng.uniform(0.05,0.99); eta=rng.uniform(0.01,1); tau=rng.uniform(0,0.5)
    Cmin=-1+(1-tau)*eta/rho
    if Cmin>=-tau: continue
    C=rng.uniform(Cmin,-tau)
    if not hyp(g,rho,eta,tau,C): continue
    w=window(g,rho,eta,tau,C,600)
    if not w: continue
    s=np.sqrt(w[0]*w[1]); n+=1
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g)
    with np.errstate(all="ignore"):
        G1=gm.g(XX,YY); X=gm.X(XX,YY)
    inL=P<=s
    e1=np.nanmax(G1[inL]); e2=np.nanmin(X[~inL])
    ok=(e1<0) and (e2>0)
    if not ok: bad+=1; print("VIOLATION",g,rho,eta,tau,C,s,e1,e2)
    recs.append((g,rho,eta,tau,C,s,qstar(g,rho,eta,tau,C)))
print("configs",n,"grid violations",bad)
# separatrix traces for 4 configs
def lim(gm,p,T=4e5):
    th=np.log(np.array(p)/(1-np.array(p)))
    sol=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-sol.y[:,-1])); return 1 if pe.min()>0.5 else 0
for r in recs[:6]:
    g,rho,eta,tau,C,s,q=r
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g)
    d=1e-5; lo,hi=1e-6,0.9999
    if not (lim(gm,(lo,1-d))==0 and lim(gm,(hi,1-d))==1): print("bracket fail",r); continue
    for _ in range(26):
        m=(lo+hi)/2
        if lim(gm,(m,1-d)): hi=m
        else: lo=m
    print("cfg g=%.3f rho=%.3f eta=%.3f tau=%.3f C=%.3f  s=%.2e  q*=%.5f  separatrix at y=1-1e-5: x=%.5f"%(g,rho,eta,tau,C,s,q,(lo+hi)/2)); sys.stdout.flush()
