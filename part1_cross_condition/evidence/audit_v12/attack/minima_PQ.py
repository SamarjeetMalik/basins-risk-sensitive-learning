# smallest values found in the audit's charts P (1-low <= 8 l, with the C term), Q (1-low >= 8 l, without it); l <= 1/8, gamma <= 0.47; to compare with the margins that cross.cpp certified there (0.42 and 0.60)
import numpy as np
from scipy.optimize import differential_evolution as DE, minimize
from attack import FG, X
np.seterr(all='ignore')
def f(p,ch):
    g=.47*p[0];t=.5*p[1];e=10**.5*p[2]
    if ch=='P': l=.125*p[3]; a_=None
    else: a_=p[6]; l=.125*p[3]*a_
    r=6*p[4]; s=1/(1+l*r); d=l*r*s
    if not(l>1e-7 and 0<d<1): return 1e3
    F,G,sc=FG(g,t,e*l,l*l,s,d)
    if F<=0: return 800.
    if G>0: return 500+min(G/sc,200)
    a=(d+(8*l-d)*p[6]) if ch=='P' else a_
    b=d*p[5]
    if not 0<a<1 or a<d: return 900.
    Fc=F if ch=='P' else 0.
    v=min(X(g,t,e*l,l*l,Fc,s,1-a,1-b,a,b),X(g,t,e*l,l*l,Fc,s,1-b,1-a,b,a)); return v if np.isfinite(v) else 1e3
for ch in 'PQ':
    best=None
    for sd in range(5):
        q=DE(f,[(1e-9,1)]+[(0,1)]*6,args=(ch,),seed=sd,popsize=25,maxiter=700,tol=1e-12); z=minimize(lambda p:f(np.clip(p,0,1),ch),q.x,method='Nelder-Mead',options=dict(maxiter=6000,xatol=1e-12,fatol=1e-14)); v=min(q.fun,z.fun); x=np.clip(z.x,0,1) if z.fun<q.fun else q.x
        if best is None or v<best[0]: best=(v,x)
    print(ch,'smallest value found %.6f'%best[0],[float('%.4g'%v) for v in best[1]],flush=True)
