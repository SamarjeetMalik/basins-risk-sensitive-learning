"""Minimise W/kappa (= (xi+g)/kappa) and xi/kappa over g<=0 in the near region and beyond; cancellation-free formulas (checked at 60 digits).
Variables: log10(om/kappa) or om, u, d=max-u, m=min, tau, eta, orientation."""
import sys, numpy as np, mpmath as mp
sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
from scipy.optimize import minimize
from defs import *
def wk(k,tau,eta,om,u,d,m,ori):
    s=1-k*eta*u; al,be=(u+d,m) if ori==0 else (m,u+d); x=1-k*eta*al; y=1-k*eta*be; rho=k*eta*eta*om
    S=al+be;q=al*be; ll=np.log
    l=lambda Y:-np.expm1(-k*ll(Y))/k
    A=om*s*s+2*s*u+k*u*u;Q=om*s*s+s*u+k*u*u; sg=k*eta*om*s; D=u-eta*om*s
    mu=(1-2*eta)*u-eta*om*s; nu=(1-eta)*u-eta*om*s; M1=1+k*mu;V=1+k*nu; c1=1+rho-2*eta;c2=1+rho-eta;c3=1+rho
    xy=x*y; Z1=om*xy+k*q+al*y+be*x; Z2=om*xy+k*q+al*y
    N=om+k; wN=om/N;kN=k/N; bb=wN*s*s+kN*u*u; zz=wN*xy+kN*q; Np=N**-k
    Ap=A**-k;Qp=Q**-k;bp=bb**-k
    fa=M1*Ap+k*D*Np*bp; fb=V*Qp; f=tau*fa+(1-2*tau)*fb
    ga=s*(2*M1*M1*Ap/A-c1*Ap-c3*Np*bp+2*k*kN*D*D*Np*bp/bb); gb=s*(V*(1+2*k*nu)*Qp/Q-c2*Qp)
    g=-eta*(1-2*k)*f+tau*ga+(1-2*tau)*gb
    A0=om+2*u;Q0=om+u;z=om+S; ep=d+m
    lnP=-(1-2*k)*np.log1p(-k*eta*u)-k*(np.log1p(-k*eta*al)+np.log1p(-k*eta*be))
    G1=eta*f*(1+(1-k)*np.expm1(lnP)/k)
    a1=(1-2*eta)*u*u-eta*u*om*(1+s);q1=(1-eta)*u*u-eta*u*om*(1+s);z1=(1-2*eta)*q-om*(eta*S-k*eta*eta*q)
    n1=2*s*M1*mu+2*(mu-eta*u*M1);n2=2*s*V*nu+nu-eta*u*V
    T1=c1*(eta*u-1-(1-k)*l(Z1)+s*l(A))+n1/A-2*a1/(A*A0)-2*s*M1*M1/A*l(A)+om/Z1+z1/(Z1*z)+(1-k*om)*l(Z1)/Z1
    T2=c2*(eta*u-1-(1-k)*l(Z2)+s*l(Q))+n2/Q-q1/(Q*Q0)-s*V*(1+2*k*nu)/Q*l(Q)+om*Z2**(-1-k)
    G4=Np*(c3*(eta*u-1+s*l(bb)-(1-k)*l(zz))+wN/zz*zz**-k+2*s*kN*D*D*bp/bb)
    W0=(tau*(om+2*ep)/(A0*z)+(1-2*tau)/Q0)/k
    return W0+tau*(T1+G4)+(1-2*tau)*T2+G1, g, f
def exact(k,tau,eta,om,u,d,m,ori):
    with mp.workdps(100):
        k,tau,eta,om,u,d,m=[mp.mpf(float(t)) for t in (k,tau,eta,om,u,d,m)]; al,be=(u+d,m) if ori==0 else (m,u+d)
        g=1-k;rho=k*eta**2*om;s=1-k*eta*u
        C=R(s,g,tau,eta,rho,k*eta*u); X=J(1-k*eta*al,1-k*eta*be,g,tau,eta,rho,C,k*eta*al,k*eta*be).xy/g; sc=(k*eta**2)**-k
        Rp=mp.diff(lambda t:R(t,g,tau,eta,rho,1-t),s,h=k*mp.mpf(10)**-30); G=Rp*s**(2*g)*rho**g/sc
        return float((X/sc+G)/k), float(G/sc*sc), float(X/k), float(X/sc/k)
rng=np.random.default_rng(7)
# sanity of the fast formula
mxe=0
for _ in range(300):
    k=.0509*10**(-12*rng.random());om=rng.choice([k*10**(6*rng.random()-3),3*rng.random()]);u=rng.uniform(.25,.9);d=rng.choice([0,rng.random()]);m=rng.random()*.5*rng.integers(0,2);tau=.5*rng.random();eta=rng.random();ori=int(rng.integers(0,2))
    a=wk(k,tau,eta,om,u,d,m,ori);b=exact(k,tau,eta,om,u,d,m,ori); mxe=max(mxe,abs(a[0]-b[0])/(1+abs(b[0])),abs(a[1]-b[1]))
print('fast formula vs definition: max error',mxe)
for k in [.0509,.03,.015,1e-3,1e-4,1e-6,1e-9,1e-12]:
    best={}
    for obj in ('W','xi'):
        bb=(9,)
        for trial in range(int(sys.argv[1])):
            ori=int(rng.integers(0,2)); mode=int(rng.integers(0,2))
            def unp(p):
                tau,eta,w,u,d,m=p; om=k*10**w; return k,tau,eta,om,u,d,m,ori
            def F(p):
                W,g,f=wk(*unp(p)); v=W if obj=='W' else W-g/k
                return v if np.isfinite(v) else 1e3
            def G(p): return -wk(*unp(p))[1]
            wmax=np.log10(4/k)
            p0=[rng.choice([.5,.5*rng.random()]),rng.choice([1,rng.random()]),rng.uniform(-6,wmax) if mode else rng.uniform(-1.5,1.5),rng.uniform(.25,1.5),rng.choice([0,rng.random()*.5]),rng.choice([0,rng.random()*.8])]
            cons=[{'type':'ineq','fun':G},{'type':'ineq','fun':lambda p:max(0,1)*(p[3]+p[4]-p[5])},{'type':'ineq','fun':lambda p:4-(k*10**p[2]+p[3]+p[4]+p[5])}]
            try:
                r=minimize(F,p0,method='SLSQP',bounds=[(0,.5),(1e-7,1),(-8,wmax),(1e-6,4),(0,4),(0,4)],constraints=cons,options=dict(maxiter=300,ftol=1e-13))
            except Exception: continue
            p=r.x
            if G(p)>-1e-12 and p[5]<=p[3]+p[4]+1e-12 and r.fun<bb[0]: bb=(r.fun,unp(p),)
        best[obj]=bb
    for obj in best:
        v,p=best[obj]; e=exact(*p); print(f"kappa {k:g} min {obj}/kappa = {v:.6f} at tau,eta={p[1]:.6g},{p[2]:.6g} om/k={p[3]/k:.5g} u={p[4]:.8g} d={p[5]:.3g} m={p[6]:.3g} ori={p[7]};  exact: W/k {e[0]:.6f} g {e[1]:.2e} X/(S gamma)/k {e[2]:.6f} xi/k {e[3]:.6f}",flush=True)
