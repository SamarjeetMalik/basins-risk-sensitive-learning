"""Interval-arithmetic certificate (mpmath.iv, outward rounding) for example E1:
 h(x)=g(x,1) = -(1-rho) w'(1-(1-rho)x) + K [w'(rho x) - w'((1-rho)x)],  K=(G-S)rho/S,
 w'(q) = gam (q+a)^(gam-1)/N  (N>0 cancels from signs).  a=1/10, gam=1/2, rho=1/4, K=5/2.
Claims: h<0 on [0, x_lo], h>0 on [x_hi, 1], h strictly increasing on [x_lo, x_hi] (so exactly one zero there).
Also checks the formula against model.py at sample points (deliberate-error test included)."""
from mpmath import iv, mpf, mp
import numpy as np, sys
iv.prec=80
a=iv.mpf(1)/10; rho=iv.mpf(1)/4; K=iv.mpf(5)/2
def wp(q):  return 1/iv.sqrt(q+a)                 # w' up to positive factor gam/N (sqrt: correctly rounded; ** with fractional exponent is not safe in mpmath.iv)
def wpp(q): r=1/iv.sqrt(q+a); return -(r*r*r)/2   # w'' up to the same factor
def h(x):   return -(1-rho)*wp(1-(1-rho)*x) + K*(wp(rho*x)-wp((1-rho)*x))
def dh(x):  return (1-rho)**2*wpp(1-(1-rho)*x) + K*(rho*wpp(rho*x)-(1-rho)*wpp((1-rho)*x))
def certify(f,lo,hi,sign,n0=64,depth=40):
    stack=[(mpf(lo)+(mpf(hi)-mpf(lo))*i/n0, mpf(lo)+(mpf(hi)-mpf(lo))*(i+1)/n0, 0) for i in range(n0)]; boxes=0
    while stack:
        l,u,d=stack.pop(); v=f(iv.mpf([l,u])); boxes+=1
        if (sign>0 and v.a>0) or (sign<0 and v.b<0): continue
        if d>depth: return False,boxes,(l,u)
        m=(l+u)/2; stack+= [(l,m,d+1),(m,u,d+1)]
    return True,boxes,None
xlo,xhi=mpf("0.0515"),mpf("0.0518")
r1=certify(h,0,xlo,-1); r2=certify(h,xhi,1,+1); r3=certify(dh,xlo,xhi,+1)
print("h<0 on [0,%s]:"%xlo,r1[:2]); print("h>0 on [%s,1]:"%xhi,r2[:2]); print("h'>0 on [xlo,xhi]:",r3[:2])
# deliberate-error test: claim h>0 on [0,1] must FAIL
print("control (must be False):",certify(h,0,1,+1,depth=12)[0])
print("control2 h<0 on [0,0.052] (must be False):",certify(h,0,mpf("0.052"),-1,depth=20)[0])
# cross-check with independent float model
sys.path.insert(0,".")
from model import Weight, Game
gm=Game(Weight("shift",a=0.1,gamma=0.5),11.0,1.0,1.0,0.25,1.0,0.0,10/3)
N=(1.1**0.5-0.1**0.5); fac=0.5/N
for x in [0.01,0.0516,0.3,0.9]:
    print(x, float(h(iv.mpf(x)).mid)*fac, gm.g(x,1.0))
ok=r1[0] and r2[0] and r3[0]; print("CERTIFIED" if ok else "NOT CERTIFIED")
