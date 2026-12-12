import numpy as np, random, sys
sys.path.insert(0,'.')
from model import Model
def F(s,g,r,e,t):
    k=1-g; d=1-s
    P3=r*s*s+d*d; P2=P3+e*s*d; P1=P3+2*e*s*d
    n1=(e-r)*s+(1-e)*d; n2=(e-r)*s+d; n3=d-r*s
    return t*n1*P1**-k+(1-2*t)*n2*P2**-k+t*n3*P3**-k
random.seed(7)
s=np.linspace(1e-6,1-1e-7,20001)
bad=0;n=0;minF=1e9
for _ in range(20000):
    t=random.uniform(0,.5); e=random.uniform(.01,1); g=random.uniform(1e-4,.9999)
    if t*e*(3-2*g)>1: continue
    r=random.uniform(1e-4,1)*(1-t)*e
    n+=1; f=F(s,g,r,e,t)
    if f.min()<=0: bad+=1; print('B3 FAIL',g,r,e,t,f.min())
print('B3 sampled',n,'fails',bad)
# B2: rho=eta, tau=0, C=0: g<0 on grid
G=np.linspace(1e-3,1-1e-3,120); worst=-1e9
for _ in range(200):
    e=random.uniform(.01,.999); g=random.uniform(.01,.99)
    M=Model('power',g,e,e,0.0,C=0.0)
    worst=max(worst,max(M.g(x,y) for x in G for y in G))
print('B2 tau=0 rho=eta max g on grid',worst)
# B2 tau>0, rho=eta, C=0: h(x)=g(x,1) vs gamma rho^g tau x^(g-1)
err=0
for _ in range(200):
    e=random.uniform(.01,.999); g=random.uniform(.01,.99); t=random.uniform(.01,.5); x=random.uniform(.01,.99)
    M=Model('power',g,e,e,t,C=0.0)
    err=max(err,abs(M.g(x,1.0)-g*e**g*t*x**(g-1))/abs(g*e**g*t*x**(g-1)))
print('B2 h formula rel err',err)
# B1: D<0 near 0 for C<=0, gamma incl 1/2
for g in [0.01,0.3,0.5,0.7,0.99]:
  for C in [0,-0.01,-1,-100]:
    M=Model('power',g,0.5,1.0,0.5,C=C)
    print(g,C,[M.D(z)<0 for z in (1e-8,1e-5,1e-3)])
