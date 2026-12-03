# Search for parameters where {r : phi' >= 0} (saddle-type points) is not an interval.  Score: max over j of min(max_{i<j} c_i, -c_j, max_{k>j} c_k), c = q^(1+k) phi' / (1 + its largest size);
# a positive score would mean two separate sets of points with f' >= 0.  DE maximises it.  Part 2: random sweeps with extreme parameters and a fine logarithmic grid.
import numpy as np, sys
from scipy.optimize import differential_evolution as DE
from multiprocessing import Pool
R=np.concatenate([np.logspace(-6,-1,120),np.linspace(.1,4,900)[1:],np.geomspace(4,400,500)[1:]])
def psi(g,t,e,l,r):
    k=1-g;P=1-2*g;w=1+l*r;a=1+2*e*r+r*r;b=1+r*r;q=1+e*r+r*r
    return -t*((q/a)**(1+k)*(2*k*(e*e-1)*w+P*(1-e*l)*a)-(q/b)**(1+k)*(2*k*w-P*b))-(1-2*t)*(k*(r+e-l)*(e+2*r)-q)
def phi(g,t,e,l,r):
    k=1-g; return t*((e-l+(1-e*l)*r)*(1+2*e*r+r*r)**-k+(r-l)*(1+r*r)**-k)+(1-2*t)*(r+e-l)*(1+e*r+r*r)**-k
def score(c):
    c=c/(1+np.abs(c)); pre=np.maximum.accumulate(c); suf=np.maximum.accumulate(c[::-1])[::-1]
    return np.max(np.minimum(np.minimum(pre[:-2],suf[2:]),-c[1:-1]))
def par(x,g0,g1,mode):
    g=g0+(g1-g0)*x[0]; t=.5*x[1]; e=10**.5*x[2] if mode<2 else 10**(-5*x[2]); l=min(1,1/e)*(x[3] if mode%2==0 else 10**(-6*x[3])); return g,t,e,l
def job(a):
    g0,g1,mode,sd=a
    q=DE(lambda x:-score(psi(*par(x,g0,g1,mode),R)),[(0,1)]*4,seed=sd,popsize=25,maxiter=300,tol=1e-12); return a,-q.fun,par(q.x,g0,g1,mode)
def sweep(a):
    sd,g0,g1=a; rng=np.random.default_rng(sd); has=multi=0; n=20000; mn=1e9; ex=None
    for i in range(n):
        u=rng.random(4); x=[rng.choice([u[j],0,1,u[j]**6,1-u[j]**6]) for j in range(4)]; g,t,e,l=par(x,g0,g1,rng.integers(0,4))
        if g<=0 or g>=.5 or t<0: continue
        c=psi(g,t,e,l,R); p=c>1e-12; m=c<-1e-12; has+=p.any()
        sg=np.where(p,1,np.where(m,-1,0)); sg=sg[sg!=0]; ch=sg[1:][sg[1:]!=sg[:-1]]; ups=(ch>0).sum()+(len(sg)>0 and sg[0]>0)
        if ups>1: multi+=1; ex=(g,t,e,l)
    return a,n,has,multi,ex
if __name__=='__main__':
    J=[(g0,g1,m,sd) for g0,g1 in((0,.05),(.05,.2),(.2,.4),(.4,.47),(.47,.4999)) for m in range(4) for sd in range(3)]
    best={}
    with Pool(8) as P:
        for a,v,p in P.imap_unordered(job,J):
            if a[:3] not in best or v>best[a[:3]][0]: best[a[:3]]=(v,p)
        for k,v in sorted(best.items()): print('largest score',k,'%.6g'%v[0],'(g,t,e,l) =',tuple(float('%.6g'%z) for z in v[1]),flush=True)
        for r in P.imap(sweep,[(100+i,*b) for i in range(8) for b in((0,.47),(.47,.5))]): print('sweep',*r,flush=True)
