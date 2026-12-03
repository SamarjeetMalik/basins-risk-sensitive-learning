"""Search for an edge start under GLOBAL cooperativity (open problem in the 167-pp notes, p.~165).
Target: X>0 on all of (0,1)^2 (grid incl. near edges), h(x)=g(x,1) <0 on (0,q) and >0 on (q,1),
D has a sink-type then saddle-type zero (trap + saddle), D>0 near 1."""
import numpy as np, sys
from model import Weight, Game
rng=np.random.default_rng(1)
u=np.concatenate([np.geomspace(1e-5,1e-2,8),np.linspace(0.02,0.98,49),1-np.geomspace(1e-2,1e-5,8)])
XX,YY=np.meshgrid(u,u)
xs=np.linspace(1e-4,1-1e-4,4001)
hits=[]
for it in range(int(sys.argv[1])):
    kind=rng.choice(["shift","mix"])
    if kind=="shift":
        W=Weight("shift",a=10**rng.uniform(-3,1),gamma=rng.uniform(0.05,0.95))
    else:
        g1,g2=rng.uniform(0.2,1,2); c=rng.uniform(0,1)
        W=Weight("mix",c=[c,1-c],gammas=[g1,g2])
    rho=rng.uniform(0.05,0.95); eta=rng.uniform(0,1); tau=rng.uniform(0,0.5)
    lam=rng.uniform(0.5,4); L=1.0; S=1.0
    # choose G so that r'(0) is near the balance point, both signs
    Gb=S+lam*L*(1-rho)/rho
    G=max(S*1.0001,Gb*(1+rng.normal(0,0.3)))
    gm=Game(W,G,L,S,rho,eta,tau,lam)
    with np.errstate(all="ignore"):
        h=gm.g(xs,1.0)
        if not np.all(np.isfinite(h)): continue
        neg=np.where(h<0)[0]
        if len(neg)==0 or neg[0]!=0: continue          # need h<0 near 0
        sc=np.where(np.diff(np.sign(h))!=0)[0]
        if len(sc)!=1: continue                          # exactly one sign change: - to +
        q=xs[sc[0]]
        D=gm.D(xs)
        if D[-1]<=0: continue                            # 1 in Z
        zc=np.where(np.diff(np.sign(D))!=0)[0]
        if len(zc)<1: continue
        if D[0]>0 and len(zc)<2: continue
        X=gm.X(XX,YY)
        if not np.all(np.isfinite(X)) or X.min()<=0: continue
        Dq=gm.D(np.sqrt(q))
    hits.append(dict(W=(W.kind,W.kw),G=G,rho=rho,eta=eta,tau=tau,lam=lam,q=q,Xmin=X.min(),Dzeros=xs[zc].tolist(),Dsqrtq=Dq))
    print(hits[-1]); sys.stdout.flush()
print("hits",len(hits))
