"""(a) Direct DE search in original variables for X/(S gamma)/kappa over the WHOLE set of thm:allone.  (b) Lemma farone attack by DE: min X/(S gamma)
over om+al+be>=4, R_tau(s)>0 (no saddle condition), several regimes; also min of the lemma's hand bound."""
import numpy as np, sys
sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
from scipy.optimize import differential_evolution
import mpmath as mp
from defs import *
def FG(k,t,e,r,d):
    s=1-d; A=r*s*s+d*d+2*e*s*d;B=r*s*s+d*d;Q=r*s*s+d*d+e*s*d
    # from D(s): sum w Q^(g-1) Qx ; own derivation
    qx1=r*s-d+e*(d-s); qx2=r*s-d-e*s; qx3=r*s-d; qy2=r*s-d+e*d
    c1=1+r-2*e;c2=1+r-e;c3=1+r
    P1,P2,P3=A**-k,Q**-k,B**-k
    F=-(t*P1*qx1+(1-2*t)*P2*qx2+t*P3*qx3)
    dF=-(t*P1*(c1-k*qx1*2*qx1/A)+(1-2*t)*P2*(c2-k*qx2*(qx2+qy2)/Q)+t*P3*(c3-k*qx3*2*qx3/B))
    return F,(2*k-1)*F+s*dF
def Xf(k,t,e,r,d,F,a,b):
    x=1-a;y=1-b; Q3=r*x*y+a*b;Q2=Q3+e*a*y;Q1=Q2+e*x*b
    o=(1-k)*(1-d)**(2*k-1)*F*(x*y)**-k
    for w,Q,v,c in((t,Q1,r-e*e,1+r-2*e),(1-2*t,Q2,r,1+r-e),(t,Q3,r,1+r)): o=o+w*Q**(-1-k)*(k*v+(1-k)*c*Q)
    return o
def L(v,lo): return 10**(-lo*(1-v))
def exact(k,t,e,r,d,a,b):
    with mp.workdps(80):
        k,t,e,r,d,a,b=[mp.mpf(float(z)) for z in (k,t,e,r,d,a,b)]; C=R(1-d,1-k,t,e,r,d); return float(J(1-a,1-b,1-k,t,e,r,C,a,b).xy/(1-k))
mode=sys.argv[1]
if mode=='direct':
    for kk in (.0509,.02,5e-3,1e-3,1e-5,1e-7):
      best=(9e9,)
      for seed in range(4):
        def un(P):
            t=.5-.5*np.where(P[0]<.1,0,L(P[0],8)); e=1-np.where(P[1]<.1,0,L(P[1],8)*(1-1e-6)); r=t*e*e*L(P[2],14)*(1-1e-12)
            k=np.full_like(t,kk)
            # candidate deltas: grid; first crossing of G (largest s with G<=0), refined, plus an extra distance
            grid=np.logspace(-12,-1e-9,120)[:,None]; 
            G=FG(k,t,e,r,grid)[1]; neg=G<=0; i=np.where(neg.any(0),neg.argmax(0),-1); has=i>=0; i=np.maximum(i,0)
            hi=grid[i,0]; lo=np.where(i>0,grid[np.maximum(i-1,0),0],hi)
            for _ in range(50):
                m=np.sqrt(lo*hi); p=FG(k,t,e,r,m)[1]>0; lo=np.where(p,m,lo);hi=np.where(p,hi,m)
            d=np.minimum(hi*(1+np.where(P[3]<.2,0,10**(6*(P[3]-.2)/.8-5))),1-1e-9)
            big=d+(1-1e-9-d)*np.where(P[4]<.1,0,L(P[4],12)); sm=(1-1e-9)*np.where(P[5]<.1,0,L(P[5],14))
            a=np.where(P[6]>.5,big,sm);b=np.where(P[6]>.5,sm,big); return k,t,e,r,d,a,b,has
        def F(P):
            with np.errstate(all='ignore'):
                k,t,e,r,d,a,b,has=un(P); f,g=FG(k,t,e,r,d); v=Xf(k,t,e,r,d,f,a,b)/k
            return np.where(has&(f>0)&(g<=1e-13)&np.isfinite(v),v,1e6)
        res=differential_evolution(F,[(0,1)]*7,vectorized=True,updating='deferred',popsize=30,maxiter=250,tol=1e-10,seed=seed,mutation=(.4,1.1),polish=False)
        if res.fun<best[0]: best=(res.fun,res.x)
      q=un(best[1][:,None]); z=[float(v[0]) for v in q[:7]]
      print(f"direct kappa {kk:g}: min X/(S gamma kappa) = {best[0]:.6f} (80 digits {exact(*z)/kk:.6f}) at 1/2-tau={.5-z[1]:.3g} 1-eta={1-z[2]:.3g} rho/(k^2)={z[3]/kk**2:.4g} delta/k={z[4]/kk:.5g} a={z[5]:.4g} b={z[6]:.4g}",flush=True)
else:
    for kk in (.051,.0509,.02,1e-3,1e-6):
      best=(9,)
      for seed in range(5):
        def un(P):
            t=.5*P[0] if seed%2 else np.where(P[0]>.3,.5,.5*P[0]); e=np.where(P[1]>.6,1.,P[1]/.6); r=t*e*e*np.where(P[2]>.5,1-1e-9*10**(9*(1-P[2])*2*.999),L(P[2]*2,9)*(1-1e-9)); k=np.full_like(t,kk)
            om=r/(k*e*e); d=np.where(P[3]>.5,L(2*P[3]-1,12)*(1-1e-9),P[3]*2*(1-1e-9))
            # a+b at least what is needed, plus extra
            need=np.maximum(4-om,0)*k*e; ex=np.where(P[4]<.4,0,L(P[4],12)*2); tot=need+ex; fr=np.where(P[5]<.1,0,np.where(P[5]>.9,1,P[5]))
            a=np.minimum(tot*fr,1-1e-12);b=np.minimum(tot-a,1-1e-12); return k,t,e,r,d,a,b,om
        def F(P):
            with np.errstate(all='ignore'):
                k,t,e,r,d,a,b,om=un(P); f,g=FG(k,t,e,r,d); v=Xf(k,t,e,r,d,f,a,b); z=om+(a+b)/(k*e)
            return np.where((f>0)&(z>=4-1e-9)&np.isfinite(v),v,1e6)
        res=differential_evolution(F,[(0,1)]*6,vectorized=True,updating='deferred',popsize=60,maxiter=500,tol=1e-12,seed=seed,mutation=(.4,1.1),polish=False)
        if res.fun<best[0]: best=(res.fun,res.x); q=un(res.x[:,None]); bz=[float(v[0]) for v in q[:7]]
      z=bz; print(f"far kappa {kk:g}: min X/(S gamma) (min x<=s NOT imposed) = {best[0]:.6f} (80 digits {exact(*z):.6f}) at tau={z[1]:.4g} eta={z[2]:.4g} rho={z[3]:.4g} om={z[3]/(kk*z[2]**2):.4g} delta={z[4]:.3g} a={z[5]:.3g} b={z[6]:.3g}",flush=True)
    # the hand bound itself over its own (rho,zeta,tau,eta,kappa) domain
    rng=np.random.default_rng(1); n=0; mn=9
    for _ in range(60):
        N=1000000; k=.051*rng.random(N)**.2; t=.5*rng.random(N)**.1; e=.5+.5*rng.random(N)**.2; r=t*e*e*rng.random(N); ze=np.minimum(.25,k*e*e/r)*rng.random(N)**.05
        bs=1+r-2*e-ze-k*(1-e); Kb=(1-k)*(.98-t*(1-e)-r); v=Kb+np.where(bs<0,1.25*t*bs,0); mn=min(mn,v.min())
    print('hand bound for eta>=1/2, 6e7 random points: min',mn)
