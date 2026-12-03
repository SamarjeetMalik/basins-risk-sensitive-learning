"""Analytic example E1: edge start under GLOBAL cooperativity.
w(q)=((q+a)^g-a^g)/((1+a)^g-a^g), a=0.1, g=1/2; tau=0, eta=1, rho=1/4, S=1, L=1, G=11,
lam chosen so (G-S)rho = lam L (1-rho)  (r'(0)=0)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from model import Weight, Game
a,gam,rho,S,L,G=0.1,0.5,0.25,1.0,1.0,11.0
lam=(G-S)*rho/(L*(1-rho))
W=Weight("shift",a=a,gamma=gam); gm=Game(W,G,L,S,rho,1.0,0.0,lam)
u=np.linspace(1e-6,1-1e-6,1201); XX,YY=np.meshgrid(u,u)
print("lam",lam,"min X on grid",gm.X(XX,YY).min())
xs=np.linspace(1e-9,1-1e-9,200001); h=gm.g(xs,1.0)
sc=np.where(np.diff(np.sign(h))!=0)[0]; print("h(0)",h[0],"h(1)",h[-1],"sign changes",len(sc))
q=brentq(lambda x:gm.g(x,1.0),xs[sc[0]],xs[sc[0]+1]); print("q*",q,"D(sqrt q*)",gm.D(np.sqrt(q)))
D=gm.D(xs); zc=np.where(np.diff(np.sign(D))!=0)[0]; c=brentq(gm.D,xs[zc[0]],xs[zc[0]+1]); print("D zeros",len(zc),"saddle c",c)
# basin along horizontal lines y=1-d: find the separatrix crossing x_sep(d)
def lim(p,T=4e4):
    th=np.log(np.array(p)/(1-np.array(p)))
    s=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-s.y[:,-1])); return 1 if pe.min()>0.5 else 0
for d in [1e-1,1e-2,1e-3,1e-4]:
    lo,hi=1e-3,0.999
    assert lim((lo,1-d))==0 and lim((hi,1-d))==1
    for _ in range(30):
        mid=(lo+hi)/2
        if lim((mid,1-d)): hi=mid
        else: lo=mid
    print(f"y=1-{d:g}: separatrix at x={(lo+hi)/2:.5f}")
