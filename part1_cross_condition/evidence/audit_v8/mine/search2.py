"""Global search (differential evolution, vectorised) over saddles (g<=0): u = root of g + extra; log-scaled distances so every regime of
omega/kappa, 1/2-tau, 1-eta, d, m relative to kappa is reached.  Also X/(S gamma)/kappa."""
import sys, numpy as np
sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
sys.argv=['x','0']
src=open('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine/search.py').read().split("rng=np.random.default_rng(7)")[0]
exec(src)
from scipy.optimize import differential_evolution
def wkv(k,tau,eta,om,u,d,m,ori):
    a=wk(k,tau,eta,om,u,d,m,0); b=wk(k,tau,eta,om,u,d,m,1)
    return np.where(ori,b[0],a[0]),a[1],a[2]
LG=14
def dec(v,lo=LG): return np.where(v<0.02,0.0,10**(-lo*(1-v)))       # v in [0,1] -> 0 or 1e-14..1
def unpack(P,k):
    th=.5*dec(P[0]); tau=.5-th; eta=1-dec(P[1])*(1-1e-9); eta=np.maximum(eta,1e-9)
    om=np.exp(np.log(1e-8*k)+P[2]*(np.log(4)-np.log(1e-8*k)))
    lo=np.full_like(om,1e-9);hi=np.full_like(om,4.0)
    gl=wk(k,tau,eta,om,lo,0*om,0*om,0)[1];gh=wk(k,tau,eta,om,hi,0*om,0*om,0)[1]
    for _ in range(70):
        mid=.5*(lo+hi); gm=wk(k,tau,eta,om,mid,0*om,0*om,0)[1]; pos=gm>0; lo=np.where(pos,mid,lo);hi=np.where(pos,hi,mid)
    u=np.where(gl<=0,1e-9,hi)+4*dec(P[3]); d=4*dec(P[4]); m=np.minimum(4*dec(P[5]),u+d)
    bad=(gh>0)&(gl>0)|(om+u+d+m>=4*1.0)
    return tau,eta,om,u,d,m,bad
for k in [.0509,.03,.01,1e-3,1e-4,1e-5,1e-6,1e-8,1e-10,1e-12]:
    for obj in ('W','xi','X'):
        bst=None
        for seed in range(3):
            def F(P):
                P=np.atleast_2d(P.T).T if P.ndim==1 else P
                with np.errstate(all='ignore'):
                    tau,eta,om,u,d,m,bad=unpack(P,k); W,g,f=wkv(k,tau,eta,om,u,d,m,P[6]>.5)
                    v=W if obj=='W' else (W-g/k)
                    if obj=='X': v=v*(k*eta**2)**-k
                v=np.where(bad|(g>1e-13)|~np.isfinite(v),1e4,v); return v
            r=differential_evolution(F,[(0,1)]*7,vectorized=True,updating='deferred',popsize=40,maxiter=400,tol=1e-12,seed=seed,mutation=(.4,1.1),recombination=.7,polish=False)
            if bst is None or r.fun<bst[0]: bst=(r.fun,r.x)
        tau,eta,om,u,d,m,bad=unpack(bst[1][:,None],k); e=exact(k,tau[0],eta[0],om[0],u[0],d[0],m[0],int(bst[1][6]>.5))
        print(f"kappa {k:g}  min {obj}/kappa {bst[0]:.6f}  at 1/2-tau={.5-tau[0]:.3g} 1-eta={1-eta[0]:.3g} om/k={om[0]/k:.5g} u={u[0]:.7g} d={d[0]:.3g} m={m[0]:.3g};  from J (100 digits): W/k {e[0]:.6f} X/(S gamma k) {e[2]:.6f} xi/k {e[3]:.6f} g {e[1]:.1e}",flush=True)
