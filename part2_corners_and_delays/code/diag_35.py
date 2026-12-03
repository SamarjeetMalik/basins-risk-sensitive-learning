"""Real obstruction or method gap? For each residual case, along the top edge (u=1-y in [1e-8,0.6]),
compare x_X(u) = largest x with X<=0 and x_g(u) = smallest x with g>=0. Prints min over u of x_g/x_X for ALL cases."""
import numpy as np
from model import Weight, Game
U=np.load("../logs/mid6_unresolved.npy")
def Xf(g,rho,eta,tau,C,x,y):
    Q3=rho*x*y+(1-x)*(1-y);Q2=Q3+eta*(1-x)*y;Q1=Q2+eta*x*(1-y)
    vr=(rho-eta**2,rho,rho);c=(1+rho-2*eta,1+rho-eta,1+rho);a=(tau,1-2*tau,tau)
    return C*g**2*rho**g*(x*y)**(g-1)+g*sum(ak*Q**(g-2)*((1-g)*v+g*ck*Q) for ak,Q,v,ck in zip(a,(Q1,Q2,Q3),vr,c))
xs=np.geomspace(1e-14,0.6,3000); us=np.geomspace(1e-8,0.6,200); R=[]
for g,rho,eta,tau,C in U[:,:5]:
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g); worst=np.inf
    for u in us:
        with np.errstate(all="ignore"):
            X=Xf(g,rho,eta,tau,C,xs,1-u); G=gm.g(xs,1-u)
        xX=xs[X<=0].max() if (X<=0).any() else 1e-300
        xG=xs[G>=0].min() if (G>=0).any() else np.inf
        worst=min(worst,xG/xX)
    R.append(worst)
R=np.array(R); print("cases",len(R),"min ratio over all cases %.3g"%R.min(),"median %.3g"%np.median(R),"#ratio<=1:",(R<=1).sum())
