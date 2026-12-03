"""Minimise the slack of Lemma Wlow by DE over its FULL hypotheses (kappa up to 1/2, any om,u,al,be with s,x,y in (0,1], M1,V,f>0), then 80-digit check.
Also the smallest value of W0 and the sign of the bracket/T4."""
import numpy as np, sys
sys.argv=['x','0']; b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
exec(open(b+'audit_v8/mine/search.py').read().split("rng=np.random.default_rng(7)")[0])
from scipy.optimize import differential_evolution
def low(k,tau,eta,om,u,d,m,log=np.log,expm1=np.expm1,mx=np.maximum,ori=0):
    al=u+d;be=m;S=al+be;q=al*be;s=1-k*eta*u;rho=k*eta*eta*om;c1=1+rho-2*eta;c2=1+rho-eta;c3=1+rho
    l=lambda Y:-expm1(-k*log(Y))/k
    a1=(1-2*eta)*u*u-eta*u*om*(1+s);q1=(1-eta)*u*u-eta*u*om*(1+s);z1=(1-2*eta)*q-om*(eta*S-k*eta*eta*q);A0=om+2*u;Q0=om+u;z=om+S
    A=A0+k*a1;Q=Q0+k*q1;Z1=z+k*z1;mu=(1-2*eta)*u-eta*om*s;nu=(1-eta)*u-eta*om*s;M1=1+k*mu;V=1+k*nu
    n1=s*M1*2*mu+2*(mu-eta*u*M1);n2=s*V*2*nu+nu-eta*u*V;N1=2+k*n1;N2=1+k*n2;B=om*s*s+k*u*u;Zb=om*s+k*q;ch=om/Zb;D=u-eta*om*s
    T1=c1*(eta*u-1-(1-k)*l(Z1)+s*l(A))+n1/A-2*a1/(A*A0)-N1/A*l(A)+om/Z1+z1/(Z1*z)+(1-k*om)*l(Z1)/Z1
    T2=c2*(eta*u-1-(1-k)*l(Z1)+s*l(Q))+n2/Q-q1/(Q*Q0)-N2/Q*l(Q)
    T3=c3*(eta*u-1)+ch+((1-k)*c3+k*ch)*log(B/Zb)+2*s*k*D*D/B
    T4=eta*(1+(1-k)*(1-2*k)*eta*u)
    fa=M1*A**-k-k*mx(eta*om-u,0)*B**-k;fb=V*Q**-k
    W0=tau*(om+2*(d+m))/(A0*z)+(1-2*tau)/Q0
    return W0/k+tau*(T1+B**-k*T3+T4*fa)+(1-2*tau)*(T2+T4*fb),M1,V,A,Q
for kk in (.5,.3,.0509,1e-3,1e-6):
  best=(9,)
  for seed in range(4):
    for ori in (0,1):
      def un(p):
        L=lambda v,n:np.where(v<.05,0,10**(-n*(1-v)))
        tau=.5-.5*L(p[0],8);eta=np.maximum(1-L(p[1],8),1e-6);cap=1/(kk*eta)
        om=np.minimum(10**(-10+12*p[2]),.999/(kk*eta*eta)); u=np.minimum(10**(-6+8*p[3]),.999*cap); d=(cap-u)*L(p[4],10)*.999;m=np.minimum((u+d),cap*.999)*L(p[5],12)
        return tau,eta,om,u,d,m
      def F(p):
        with np.errstate(all='ignore'):
          a=un(p); W,g,f=wk(kk,*a,ori); lb,M1,V,A,Q=low(kk,*a); sl=(W-lb)/(1+abs(W))
          return np.where((f>0)&(M1>0)&(V>0)&(A>0)&(Q>0)&np.isfinite(sl),sl,9)
      r=differential_evolution(F,[(0,1)]*6,vectorized=True,updating='deferred',popsize=40,maxiter=300,tol=0,seed=seed,polish=False)
      if r.fun<best[0]: best=(r.fun,r.x,ori)
  a=[float(t[0]) for t in un(best[1][:,None])]
  with mp.workdps(90):
    kM=mp.mpf(kk);am=[mp.mpf(t) for t in a]; lb=low(kM,*am,log=mp.log,expm1=mp.expm1,mx=max)[0]
    tau,eta,om,u,d,m=am; al,be=(u+d,m) if best[2]==0 else (m,u+d); g=1-kM;rho=kM*eta**2*om;s=1-kM*eta*u
    C=R(s,g,tau,eta,rho,kM*eta*u);X=J(1-kM*eta*al,1-kM*eta*be,g,tau,eta,rho,C,kM*eta*al,kM*eta*be).xy/g;sc=(kM*eta**2)**-kM
    Rp=mp.diff(lambda t:R(t,g,tau,eta,rho,1-t),s,h=kM*eta*min(u,1)*mp.mpf(10)**-30);W=(X/sc+Rp*s**(2*g)*rho**g/sc)/kM
  print(f"kappa {kk}: smallest relative slack (W/k - bound)/(1+|W/k|) = {best[0]:.3e}; at 90 digits slack {mp.nstr(W-lb,5)} (W/k {mp.nstr(W,6)}) at tau,eta,om,u,d,m =",['%.4g'%t for t in a],flush=True)
