import random
from num import Xmine
def dXf(x,y,g,r,e,t,C,wrt):
    k=1-g; a=(t,1-2*t,t); c=(1+r-2*e,1+r-e,1+r); vr=(r-e*e,r,r)
    Q3=r*x*y+(1-x)*(1-y); Q2=Q3+e*(1-x)*y; Q1=Q2+e*x*(1-y); Q=(Q1,Q2,Q3)
    if wrt=='x':
        d2=r*y-(1-y+e*y); dQ=(d2+e*(1-y),d2,d2+e*y); s=-k*g*C*r**g*x**(-k-1)*y**(-k)
    else:
        d3=r*x-(1-x); d2=d3+e*(1-x); dQ=(d2-e*x,d2,d3); s=-k*g*C*r**g*y**(-k-1)*x**(-k)
    return s+sum(-a[i]*k*dQ[i]*Q[i]**(g-3)*((2-g)*vr[i]+g*c[i]*Q[i]) for i in range(3))
rng=random.Random(0); m=0
for _ in range(2000):
    g=rng.uniform(.05,.95);r=rng.uniform(.01,.99);e=rng.uniform(.05,1);t=rng.uniform(0,.5);C=rng.uniform(0,3)
    x=rng.uniform(.1,.9);y=rng.uniform(.1,.9);hh=1e-6
    fx=(Xmine(x+hh,y,g,r,e,t,C)-Xmine(x-hh,y,g,r,e,t,C))/(2*hh)/g
    fy=(Xmine(x,y+hh,g,r,e,t,C)-Xmine(x,y-hh,g,r,e,t,C))/(2*hh)/g
    m=max(m,abs(fx-dXf(x,y,g,r,e,t,C,'x'))/(1+abs(fx)),abs(fy-dXf(x,y,g,r,e,t,C,'y'))/(1+abs(fy)))
print('dX formula vs FD max rel err',m)
