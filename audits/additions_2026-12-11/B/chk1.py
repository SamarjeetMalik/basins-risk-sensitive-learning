import math, random, sys
sys.path.insert(0,'.')
from model import Model
def Ffun(s,g,r,e,t):
    k=1-g; d=1-s
    P3=r*s*s+d*d; P2=P3+e*s*d; P1=P3+2*e*s*d
    n1=(e-r)*s+(1-e)*d; n2=(e-r)*s+d; n3=d-r*s
    return t*n1*P1**-k+(1-2*t)*n2*P2**-k+t*n3*P3**-k
def Rt(s,g,r,e,t): return s**(1-2*g)*r**-g*Ffun(s,g,r,e,t)
# cross-check D formula vs model
for _ in range(5):
    g=random.uniform(.01,.99); r=random.uniform(.01,.99); e=random.uniform(.01,1); t=random.uniform(0,.5); C=random.uniform(-1,1); z=random.uniform(.01,.99)
    M=Model('power',g,r,e,t,C=C)
    print('Dcheck', M.D(z), g*r**g*z**(2*g)*(C-Rt(z,g,r,e,t)))
# B5 example
g,r,e,t=1/50,12/25,1,0.5
M0=Model('power',g,r,e,t,C=0.0)
import numpy as np
zs=np.linspace(1e-4,1-1e-6,200001)
Fv=np.array([Ffun(z,g,r,e,t) for z in zs])
ch=np.where(np.sign(Fv[:-1])!=np.sign(Fv[1:]))[0]
print('B5 F sign changes near', zs[ch], 'min|F| local', )
def zero(a,b,f):
    for _ in range(200):
        c=(a+b)/2
        if f(a)*f(c)<=0: b=c
        else: a=c
    return (a+b)/2
f=lambda s:Ffun(s,g,r,e,t)
s1=zero(zs[ch[0]],zs[ch[0]+1],f); s2=zero(zs[ch[1]],zs[ch[1]+1],f)
print('zeros',s1,s2)
print('X/g at (1,1)', M0.X(1-1e-12,1-1e-12)/g, ' at 1e-6', M0.X(1e-6,1e-6)/g)
# cross min on grid
def crossmin(M, lo, hi, n=400):
    best=(1e9,None)
    grid=sorted(set(list(np.linspace(1e-6,1,n))+[lo,hi]+list(np.geomspace(1e-9,1e-2,40))))
    for x in grid:
        for y in grid:
            if max(x,y)>=lo and min(x,y)<=hi:
                v=M.X(x,y)/M.par
                if v<best[0]: best=(v,(x,y))
    return best
print('X0 cross min', crossmin(M0,s1,s1))
# limit: for small C, candidates and min of X_C on K(s-,s+)
for C in [1e-2,1e-3,1e-4,1e-6]:
    Rv=np.array([Rt(z,g,r,e,t) for z in zs])-C
    idx=np.where(np.sign(Rv[:-1])!=np.sign(Rv[1:]))[0]
    zz=[zero(zs[i],zs[i+1],lambda s:Rt(s,g,r,e,t)-C) for i in idx]
    cands=[z for z in zz if (Rt(z+1e-9,g,r,e,t)-Rt(z-1e-9,g,r,e,t))<=0]
    MC=Model('power',g,r,e,t,C=C)
    print('C',C,'zeros',zz,'cands',cands, 'min X_C/g on K', crossmin(MC,min(cands),max(cands),200))
