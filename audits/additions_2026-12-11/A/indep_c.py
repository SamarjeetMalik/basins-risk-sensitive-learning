# c = g(tau') - g(tau) = (tau'-tau) * d/dx Phi; check sign at random points incl. near edges, small gamma
from basinlib import *
rng=np.random.default_rng(3); n=400000
G=np.exp(rng.uniform(np.log(1e-3),0,n)); R=rng.uniform(1e-4,1-1e-4,n); E=rng.uniform(1e-4,1,n)
xx=1/(1+np.exp(-rng.uniform(-12,12,n))); yy=1/(1+np.exp(-rng.uniform(-12,12,n)))
c=gf(xx,yy,0.5,R,E,G,1.0)-gf(xx,yy,0.0,R,E,G,1.0)
print('min c', np.nanmin(c), 'count<=0', int((c<=0).sum()), 'nan', int(np.isnan(c).sum()))
i=np.nanargmin(c); print('at', xx[i],yy[i],G[i],R[i],E[i])
