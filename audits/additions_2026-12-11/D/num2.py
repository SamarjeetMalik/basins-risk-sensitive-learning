import random, math
from scipy.optimize import differential_evolution
from num import Xmine, Xi, h
rng=random.Random(3)
worst=1e9; cnt=0; bad=[]
while cnt<300:
    g=rng.choice([rng.uniform(0.001,0.05),rng.uniform(0.05,0.95),rng.uniform(0.95,0.999)])
    e=rng.choice([rng.uniform(0.001,0.1),rng.uniform(0.1,1),1.0]); t=rng.choice([0.5,rng.uniform(0,.5)])
    r=rng.uniform(1e-4,t*e*e) if t*e*e>1e-4 else None
    if r is None: continue
    C=rng.choice([0.0,rng.expovariate(1),rng.expovariate(.05)])
    if h(r,g,r,e,t)>0: continue
    cnt+=1
    X11=Xmine(1,1,g,r,e,t,C)/g
    f=lambda z: Xmine(z[0],z[1],g,r,e,t,C)/g - X11
    res=differential_evolution(f,[(1e-6,1),(1e-6,1)],seed=cnt,tol=1e-12,polish=True)
    gap=res.fun/(1+abs(X11))
    if gap<worst: worst=gap; wc=(g,r,e,t,C,res.x,res.fun)
    if res.fun< -1e-10*(1+abs(X11)): bad.append((g,r,e,t,C,res.x,res.fun))
print('DE cases',cnt,'worst rel gap',worst,wc); print('bad',bad[:5])
# exact Xi=0 cases: C = C_coop >=0
for (g,r,e,t) in [(0.5,0.2,1,.5),(0.1,0.3,1,.5),(0.9,0.05,1,.5),(0.3,0.01,0.3,.5),(0.999,0.01,1,.5)]:
    Cc=(t*(1-g)*e*e-r*(1-g*e))/(g*r*r)-1
    if Cc<0: print('Ccoop<0 for',g,r,e,t,Cc); continue
    X11=Xmine(1,1,g,r,e,t,Cc)/g
    f=lambda z: Xmine(z[0],z[1],g,r,e,t,Cc)/g
    res=differential_evolution(f,[(1e-6,1),(1e-6,1)],seed=1,tol=1e-14)
    print('Xi=0',g,r,e,t,'C',Cc,'X11',X11,'min',res.fun,res.x)
# C=0, Xi=0: need h(rho)=0 -> b rho = a
g,e,t=0.5,1.0,0.5
# solve g*(1+r-e)*r = (1-g)*(t e^2 - r)
import numpy as np
from scipy.optimize import brentq
r=brentq(lambda r: g*(1+r-e)*r-(1-g)*(t*e*e-r),1e-9,t*e*e)
print('C=0 Xi=0 rho',r,'Xi',Xi(g,r,e,t,0), 'min', differential_evolution(lambda z: Xmine(z[0],z[1],g,r,e,t,0)/g,[(1e-6,1),(1e-6,1)],seed=2,tol=1e-14).fun)
