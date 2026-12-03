"""Power weighting with C<0. Edge incentive h=g(.,1) closed form check; C<-tau example: separatrix start vs q*."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from model import Weight, Game
def make(gam,rho,eta,tau,C,S=1.0,G=2.0,L=1.0):
    lam=(G-S-C*S)/(L*((1-rho)/rho)**gam)
    return Game(Weight("power",gamma=gam),G,L,S,rho,eta,tau,lam)
def qstar(gam,rho,eta,tau,C):
    Th=-rho**gam*(C+tau)/((1-tau)*(rho-eta))
    return eta/(Th**(-1/(1-gam))-rho+eta)
gam,rho,eta,tau,C=[float(v) for v in sys.argv[1:6]]
gm=make(gam,rho,eta,tau,C); print("C check",gm.C_power(),"g11",gm.g(1-1e-12,1-1e-12))
xs=np.linspace(1e-9,1-1e-9,400001); h=gm.g(xs,1.0)
sc=np.where(np.diff(np.sign(h))!=0)[0]
print("h sign changes",len(sc),[ (xs[i], 'up' if h[i]<0 else 'down') for i in sc],"formula q*",qstar(gam,rho,eta,tau,C))
D=gm.D(xs); zc=np.where(np.diff(np.sign(D))!=0)[0]; print("D(0+)",D[1],"D zeros",[round(xs[i],5) for i in zc])
u=np.concatenate([np.geomspace(1e-6,1e-2,30),np.linspace(0.01,0.99,197),1-np.geomspace(1e-2,1e-6,30)]); XX,YY=np.meshgrid(u,u); Xv=gm.X(XX,YY)
neg=Xv<=0
mins=np.minimum(XX,YY)
print("X<=0 points",neg.sum()," max min(x,y) among them",mins[neg].max() if neg.any() else None)
# strip where g<0 for all y
for q0 in [0.001,0.01,0.05,0.1,0.2]:
    xq=np.linspace(1e-7,q0,300); yq=np.concatenate([np.geomspace(1e-7,1e-2,50),np.linspace(0.01,1-1e-9,300)])
    A,B=np.meshgrid(xq,yq); print(" q0",q0,"max g on (0,q0)x(0,1)",gm.g(A,B).max())
def lim(p,T=2e5):
    th=np.log(np.array(p)/(1-np.array(p)))
    s=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-s.y[:,-1])); return 1 if pe.min()>0.5 else 0
for d in [1e-1,1e-2,1e-3,1e-4]:
    lo,hi=1e-4,0.9999
    if not (lim((lo,1-d))==0 and lim((hi,1-d))==1): print("bracket fails at d",d); continue
    for _ in range(28):
        mid=(lo+hi)/2
        if lim((mid,1-d)): hi=mid
        else: lo=mid
    print(f"y=1-{d:g}: separatrix at x={(lo+hi)/2:.5f}")
