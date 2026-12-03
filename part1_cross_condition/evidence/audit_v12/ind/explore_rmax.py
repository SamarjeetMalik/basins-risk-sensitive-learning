# float exploration (not rigorous): largest r and z over points with f>0, f'>=0 for gamma<=0.47, by range of l
import numpy as np
rng=np.random.default_rng(1)
def ff(g,t,e,l,r):
    k=1-g;P=1-2*g;w=1+l*r;a=1+2*e*r+r*r;b=1+r*r;q=1+e*r+r*r
    phi=t*((e-l+(1-e*l)*r)*a**-k+(r-l)*b**-k)+(1-2*t)*(r+e-l)*q**-k
    d=-(t*(a**(-1-k)*(2*k*(e*e-1)*w+P*(1-e*l)*a)-b**(-1-k)*(2*k*w-P*b))+(1-2*t)*q**(-1-k)*(k*(r+e-l)*(e+2*r)-q))
    return phi,d
for lo,hi in ((0,.05),(.05,.1),(.1,1/6),(1/6,.2),(.2,.3),(.3,.6),(.6,1)):
    best=(-1,);bz=(-1,)
    for it in range(60):
        n=400000
        if it<20 or best[0]<0:
            g=rng.uniform(0,.47,n);t=rng.uniform(0,.5,n);e=rng.uniform(0,10**.5,n);l=rng.uniform(lo,hi,n);r=24*rng.uniform(0,1,n)**2
        else:
            b=best[1] if it%2 else bz[1]; sc=10**rng.uniform(-5,0,n)
            X=[np.clip(b[i]+sc*rng.normal(size=n)*w,a0,a1) for i,(w,a0,a1) in enumerate(((.2,0,.47),(.2,0,.5),(1,0,10**.5),(.1,lo,hi),(5,0,200)))]
            g,t,e,l,r=X
        ok=(e*l<=1); F,d=ff(g,t,e,l,r); ok&=(F>0)&(d>=0)
        if not ok.any(): continue
        i=np.argmax(np.where(ok,r,-1)); z=r/(1+l*r); j=np.argmax(np.where(ok,z,-1))
        if r[i]>best[0]: best=(r[i],(g[i],t[i],e[i],l[i],r[i]))
        if z[j]>bz[0]: bz=(z[j],(g[j],t[j],e[j],l[j],r[j]))
    print(lo,hi,best,bz,flush=True)
