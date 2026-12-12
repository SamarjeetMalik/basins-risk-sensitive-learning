import math, random, sys
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0,'.')
from model import Model

def Xmine(x,y,g,r,e,t,C):
    k=1-g
    Q3=r*x*y+(1-x)*(1-y); Q2=Q3+e*(1-x)*y; Q1=Q2+e*x*(1-y)
    Q=(Q1,Q2,Q3); a=(t,1-2*t,t); c=(1+r-2*e,1+r-e,1+r); vr=(r-e*e,r,r)
    s=sum(a[i]*Q[i]**(g-2)*(k*vr[i]+g*c[i]*Q[i]) for i in range(3))
    return C*g*g*r**g*(x*y)**(g-1)+g*s

def Xfd(M,x,y,h=1e-4):
    J=M.J
    return (J(x+h,y+h)-J(x+h,y-h)-J(x-h,y+h)+J(x-h,y-h))/(4*h*h)

random.seed(1)
# 1. check formula vs model.py and vs finite difference of J
mx=0;mfd=0
for _ in range(3000):
    g=random.uniform(0.02,0.98); r=random.uniform(0.01,0.99); e=random.uniform(0.02,1); t=random.uniform(0,.5); C=random.expovariate(1)
    M=Model('power',g,r,e,t,C=C)
    x=random.uniform(0.05,0.95); y=random.uniform(0.05,0.95)
    a=Xmine(x,y,g,r,e,t,C); b=M.X(x,y); f=Xfd(M,x,y)
    mx=max(mx,abs(a-b)/(1+abs(b))); mfd=max(mfd,abs(a-f)/(1+abs(a)))
print('formula vs model.py rel',mx,' vs FD of J rel',mfd)

def Xi(g,r,e,t,C): return g*r*r*(1+C)+r*(1-g*e)-t*(1-g)*e*e
def h(Q,g,r,e,t):
    a=(1-g)*(t*e*e-r); b=g*(1+r-e); return Q**(g-2)*(b*Q-a)

def minX(g,r,e,t,C,nstart=12,rng=None):
    f=lambda z: Xmine(z[0],z[1],g,r,e,t,C)/g
    best=(f([1,1]),(1.0,1.0))
    starts=[(1,1),(1,.5),(.5,1),(.2,.2),(.05,.05),(.9,.9),(.99,.99)]+[(rng.uniform(1e-3,1),rng.uniform(1e-3,1)) for _ in range(nstart)]
    for s in starts:
        res=minimize(f,s,method='L-BFGS-B',bounds=[(1e-6,1),(1e-6,1)])
        if res.fun<best[0]: best=(res.fun,tuple(res.x))
    # Nelder-Mead polish from best with clipping
    return best

rng=random.Random(7)
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
viol_iff=0; viol_min=0; viol_iv=0; viol_v=0; nneg=0; nhneg=0; worst=0
cases=[]
for it in range(N):
    mode=rng.random()
    g=rng.choice([rng.uniform(0.001,0.05),rng.uniform(0.05,0.95),rng.uniform(0.95,0.999)])
    e=rng.choice([rng.uniform(0.001,0.1),rng.uniform(0.1,1),1.0])
    t=rng.choice([0.5,0.0,rng.uniform(0,.5),0.5])
    r=rng.uniform(1e-3,0.999) if rng.random()<.3 else rng.uniform(1e-3,max(2e-3,t*e*e*1.2))
    r=min(r,0.999)
    C=rng.choice([0.0,rng.expovariate(1),rng.uniform(0,0.1),rng.expovariate(0.1)])
    X11=Xmine(1,1,g,r,e,t,C)/g
    xi=Xi(g,r,e,t,C)
    assert abs(X11*r**(2-g)-xi)<1e-8*(1+abs(xi)), (X11*r**(2-g),xi)
    m,arg=minX(g,r,e,t,C,rng=rng)
    pos = m>0
    if xi<=0: nneg+=1
    # (ii): X>0 everywhere iff xi>0. Numerical: if xi>0 require m>0 (allow tiny tol); if xi<=0 X11<=0.
    if xi>0 and m<=0: viol_iff+=1; cases.append(('iff',g,r,e,t,C,m,arg,xi))
    hr=h(r,g,r,e,t)
    if hr<=0:
        nhneg+=1
        if m < X11 - 1e-9*(1+abs(X11)): viol_min+=1; cases.append(('min',g,r,e,t,C,m,arg,X11))
    # (iv) and (v): random points
    a=(1-g)*(t*e*e-r); b=g*(1+r-e)
    for _ in range(40):
        x=rng.uniform(1e-4,1); y=rng.uniform(1e-4,1)
        if rng.random()<.3: x=1.0
        X=Xmine(x,y,g,r,e,t,C)/g
        Q1=(r*x*y+(1-x)*(1-y))+e*(1-x)*y+e*x*(1-y)
        if r<t*e*e and C>0 and Q1>=a/b and X<=0: viol_iv+=1; cases.append(('iv',g,r,e,t,C,x,y,X))
        if r<t*e*e and C>0 and X<=0:
            lhs=(1-x)+(1-y); rhs=(a/b-r)/min(e-r,(1-r)/2)
            if not lhs<rhs: viol_iv+=1; cases.append(('ivtri',g,r,e,t,C,x,y,X))
        if r<=e:
            s=rng.uniform(1e-3,0.999)
            if min(x,y)<=s:
                ms=r*s+e*(1-s)
                bd=C*g*r**g*s**(-(1-g))+min(h(ms,g,r,e,t),h(1,g,r,e,t))
                if X < bd-1e-9*(1+abs(bd)): viol_v+=1; cases.append(('v',g,r,e,t,C,x,y,s,X,bd))
print('N',N,'xi<=0:',nneg,'h(rho)<=0:',nhneg)
print('viol iff',viol_iff,'viol min-at-corner',viol_min,'viol iv',viol_iv,'viol v',viol_v)
for c in cases[:20]: print(c)
