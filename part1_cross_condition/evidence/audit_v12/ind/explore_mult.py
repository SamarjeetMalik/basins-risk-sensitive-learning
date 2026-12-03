# float: for each multiplier m, search for interior negative local minima of m(r) phi'(r) on (0,22): report how far from failing
import numpy as np, sys
rng=np.random.default_rng(3)
def phip(g,t,e,l,r):
    k=1-g;P=1-2*g;w=1+l*r;a=1+2*e*r+r*r;b=1+r*r;q=1+e*r+r*r
    return -(t*(a**(-1-k)*(2*k*(e*e-1)*w+P*(1-e*l)*a)-b**(-1-k)*(2*k*w-P*b))+(1-2*t)*q**(-1-k)*(k*(r+e-l)*(e+2*r)-q)),a,b,q,k
r=np.concatenate([np.linspace(0,3,1200),np.linspace(3,22,1500)[1:]])[None]
cnt={};ex={}
for it in range(60):
    n=400
    g=rng.uniform(0,.47,(n,1));t=.5*rng.uniform(0,1,(n,1))**.5;e=rng.uniform(0,10**.5,(n,1));l=rng.uniform(0,1,(n,1))*np.minimum(1,1/e)
    if it%3==0: g[:]=.47*rng.integers(0,2,(n,1)); t[:]=.5
    if it%4==0: l=rng.integers(0,2,(n,1))*np.minimum(1,1/e)
    p,a,b,q,k=phip(g,t,e,l,r)
    for nm,m in (('b',b**(1+k)),('q',q**(1+k)),('a',a**(1+k)),('b+',b**(1.5+k)),('one',1),('bk',b**k)):
        x=p*m; bad=(x[:,1:-1]<0)&(x[:,1:-1]<x[:,:-2]-1e-13)&(x[:,1:-1]<x[:,2:]-1e-13)
        w=bad.any(1); cnt[nm]=cnt.get(nm,0)+w.sum()
        if w.any() and nm not in ex:
            i=np.argmax(w); j=np.argmax(bad[i]); ex[nm]=[float(v[i,0]) for v in(g,t,e,l)]+[float(r[0,j+1]),float(x[i,j+1])]
print(cnt); print(ex)
