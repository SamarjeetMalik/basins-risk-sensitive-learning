import numpy as np, sys
from uniform_mid4 import Gc4, Kc4
from uniform_mid import Xs
A=np.load("../logs/uniform_mid3_sample.npy"); cov=np.load("../logs/uniform_mid4_cov.npy")
F=A[cov==0]; print("failures",len(F)); sys.stdout.flush()
# check redundancy of tau eta^2<=rho on whole sample
print("any tau*eta^2>rho with g11>0,C<0:", any((r[3]*r[2]**2>r[1]) for r in A))
rec=[]
for g,rho,eta,tau,C,*_ in F[:250]:
    smin=next(s for s in np.geomspace(1e-18,0.5,800) if Xs(s,g,rho,eta,tau,C))
    ell=1/(1+rho)*0.9999; x1=smin/ell; pmax=(2-g)/(1-g)
    ok=None
    for p in np.linspace(1.02,min(pmax*0.995,40),40):
        As=np.geomspace(max(x1*1.0001,1e-14),1/(1+rho)*0.9999,300)
        kc=[a for a in As if Kc4(x1,a,p,g,rho,eta,tau,C)]
        if not kc: continue
        amin=min(kc)   # Kc easier for larger a; Gc easier for smaller a
        if Gc4(amin,p,g,rho,eta,tau,C,N=64): ok=(p,amin); break
    rec.append((g,rho,eta,tau,C,ok is not None))
R=np.array(rec,float); print("refined search rescues %d of %d"%(R[:,5].sum(),len(R)))
U=R[R[:,5]==0]; print("still failing: gamma range",U[:,0].min() if len(U) else None,"median gamma",np.median(U[:,0]) if len(U) else None)
print("still failing |C|/tau median",np.median(-U[:,4]/U[:,3]) if len(U) else None, " tau median",np.median(U[:,3]) if len(U) else None)
print(U[:8])
