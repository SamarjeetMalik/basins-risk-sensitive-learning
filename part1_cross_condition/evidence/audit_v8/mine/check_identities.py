"""(1) exact polynomial identities (own polynomial class over Q);  (2) tex formulas (transcribed by me) against the definition of J;
(3) Lemma Wlow: 'exactly' claims of the four groups and the inequality, 60+ digits."""
import sys, random
sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
from fractions import Fraction as F
VARS=['k','e','o','u','al','be','t']
class Po:
    def __init__(s,d): s.d={m:c for m,c in d.items() if c!=0}
    @staticmethod
    def c(x): return x if isinstance(x,Po) else Po({(0,)*7:F(x)})
    def __add__(a,b):
        b=Po.c(b); d=dict(a.d)
        for m,c in b.d.items(): d[m]=d.get(m,0)+c
        return Po(d)
    __radd__=__add__
    def __neg__(a): return Po({m:-c for m,c in a.d.items()})
    def __sub__(a,b): return a+(-Po.c(b))
    def __rsub__(a,b): return Po.c(b)-a
    def __mul__(a,b):
        b=Po.c(b); d={}
        for m,c in a.d.items():
            for n,e in b.d.items():
                q=tuple(i+j for i,j in zip(m,n)); d[q]=d.get(q,0)+c*e
        return Po(d)
    __rmul__=__mul__
    def diff(a,j): return Po({tuple(x-(i==j) for i,x in enumerate(m)):c*m[j] for m,c in a.d.items() if m[j]>0})
    def zero(a): return not a.d
k,e,o,u,al,be,t=[Po({tuple(int(i==j) for i in range(7)):F(1)}) for j in range(7)]
s=1-k*e*u; x=1-k*e*al; y=1-k*e*be; rho=k*e*e*o; dl=k*e*u; a=k*e*al; b=k*e*be; sg=k*e*o*s
ke2=k*e*e
A=o*s*s+2*s*u+k*u*u; B=o*s*s+k*u*u; Q=o*s*s+s*u+k*u*u
M1=s-sg+k*(1-e)*u; V=s-sg+k*u; c1=1+rho-2*e; c2=1+rho-e; c3=1+rho
Au=2*s-2*sg+2*k*(1-e)*u; Qu=s-2*sg+k*(2-e)*u
Z3=o*x*y+k*al*be; Z2=Z3+al*y; Z1=Z2+x*be
# originals
AA=rho*s*s+dl*dl+2*e*s*dl; BB=rho*s*s+dl*dl; QQ=rho*s*s+dl*dl+e*s*dl
m1=e*s-rho*s+(1-e)*dl; m2=rho*s-dl-e*s; m3=dl-rho*s
q3=rho*x*y+a*b; q2=q3+e*a*y; q1_=q2+e*x*b
Sg=al+be; q=al*be; A0=o+2*u; Q0=o+u; z=o+Sg
a1=(1-2*e)*u*u-e*u*o*(1+s); q1=(1-e)*u*u-e*u*o*(1+s); z1=(1-2*e)*q-o*(e*Sg-k*e*e*q)
mu=(1-2*e)*u-e*o*s; nu=(1-e)*u-e*o*s; al1=2*mu; be1=2*nu
n1=s*M1*al1+2*(mu-e*u*M1); n2=s*V*be1+nu-e*u*V
ids={'A_eta':AA-ke2*A,'B':BB-ke2*B,'Q_d':QQ-ke2*Q,'m1':m1-e*M1,'m2':m2+e*V,'m3':m3-k*e*(u-e*o*s),'Q3':q3-ke2*Z3,'Q2':q2-ke2*Z2,'Q1':q1_-ke2*Z1,
 'A_u':A.diff(3)-Au,'Q_u':Q.diff(3)-Qu,'B_u':B.diff(3)-2*k*(u-e*o*s),'M1_u':M1.diff(3)-k*c1,'V_u':V.diff(3)-k*c2,'(u-eos)_u':(u-e*o*s).diff(3)-c3,
 'rho-eta^2':(rho-e*e)+e*e*(1-k*o),'A=A0+k a1':A-A0-k*a1,'Q':Q-Q0-k*q1,'Z1':Z1-z-k*z1,'M1':M1-1-k*mu,'V':V-1-k*nu,'Au=2+k al1':Au-2-k*al1,'Qu=1+k be1':Qu-1-k*be1,
 'N1':s*M1*Au-2-k*n1,'N2':s*V*Qu-1-k*n2,'Zbar-Z3 = o(s-xy)':(o*s+k*q)-Z3-o*(s-x*y),'Z1-Z2':Z1-Z2-x*be}
print('polynomial identities:',{n:p.zero() for n,p in ids.items()}); print('ALL',all(p.zero() for p in ids.values()))
import mpmath as mp
from defs import *
mp.mp.dps=80; M=mp.mpf; random.seed(11); r=random.random
bad={'g1':0,'g2':0,'g3':0,'g4':0,'low':0}; mx=M(0); mxe=M(0); n=0; minsl=M(99)
for it in range(int(sys.argv[1])):
    K=M('0.0509')*M(10)**(-r()*random.choice([0.1,1,10])); tau=M(random.choice([.5,r()/2,0,.5-10**(-1-8*r())])); et=M(random.choice([1,r(),10**(-8*r())]))
    om=random.choice([M(4*r()),K*M(10)**(8*r()-4),M(10)**(-12*r())]); uu=M(random.choice([4*r(),10**(-6*r()),1]))
    if om>4: continue
    al_=uu+M(random.choice([0,r(),10**(-9*r()),3*r()])); be_=M(random.choice([0,r()*float(al_),10**(-9*r()),float(al_)]))
    if om+al_+be_>=4: continue
    if r()<.5: al_,be_=be_,al_
    S_=1-K*et*uu; X_=1-K*et*al_; Y_=1-K*et*be_; rh=K*et**2*om; g=1-K
    sig=K*et*om*S_
    A=om*S_**2+2*S_*uu+K*uu**2; B=om*S_**2+K*uu**2; Q=om*S_**2+S_*uu+K*uu**2
    M1=S_-sig+K*(1-et)*uu; V=S_-sig+K*uu; c1=1+rh-2*et;c2=1+rh-et;c3=1+rh
    Au=2*S_-2*sig+2*K*(1-et)*uu; Qu=S_-2*sig+K*(2-et)*uu; Z3=om*X_*Y_+K*al_*be_; Z2=Z3+al_*Y_; Z1=Z2+X_*be_; D=uu-et*om*S_
    f=tau*(M1*A**-K+K*D*B**-K)+(1-2*tau)*V*Q**-K
    gg=-et*(1-2*K)*f+S_*tau*(M1*Au*A**(-1-K)-c1*A**-K-c3*B**-K+2*K**2*D**2*B**(-1-K))+S_*(1-2*tau)*(V*Qu*Q**(-1-K)-c2*Q**-K)
    xi=(1-K)*S_**(1-2*g)*et*f*(X_*Y_)**-K+tau*((1-K)*c1*Z1**-K-(1-K*om)*Z1**(-1-K))+(1-2*tau)*((1-K)*c2*Z2**-K+K*om*Z2**(-1-K))+tau*((1-K)*c3*Z3**-K+K*om*Z3**(-1-K))
    n+=1; sc=(K*et**2)**-K
    if n%10==0:
        with mp.workdps(150):
            C=R(S_,g,tau,et,rh,K*et*uu); Xd=J(X_,Y_,g,tau,et,rh,C,K*et*al_,K*et*be_).xy/g
            FR=C*S_**(2*g-1)*rh**g; GR=mp.diff(lambda t_:R(t_,g,tau,et,rh,1-t_),S_,h=K*et*M(10)**-50)*S_**(2*g)*rh**g
        mxe=max(mxe,abs(FR/(et*sc*f)-1),abs(Xd-sc*xi)/(1+abs(Xd))); 
        mx=max(mx,abs(GR-sc*gg)/(1+abs(GR)))
    if f<=0: continue
    Sg=al_+be_; q=al_*be_; A0=om+2*uu;Q0=om+uu;z=om+Sg; l=lambda Y:-mp.expm1(-K*mp.log(Y))/K
    a1=(1-2*et)*uu**2-et*uu*om*(1+S_); q1=(1-et)*uu**2-et*uu*om*(1+S_); z1=(1-2*et)*q-om*(et*Sg-K*et**2*q)
    mu=(1-2*et)*uu-et*om*S_; nu=(1-et)*uu-et*om*S_; n1=S_*M1*2*mu+2*(mu-et*uu*M1); n2=S_*V*2*nu+nu-et*uu*V; N1=S_*M1*Au;N2=S_*V*Qu
    Zb=om*S_+K*q; ch=om/Zb
    T1=c1*(et*uu-1-(1-K)*l(Z1)+S_*l(A))+n1/A-2*a1/(A*A0)-N1/A*l(A)+om/Z1+z1/(Z1*z)+(1-K*om)*l(Z1)/Z1
    T2=c2*(et*uu-1-(1-K)*l(Z1)+S_*l(Q))+n2/Q-q1/(Q*Q0)-N2/Q*l(Q)
    T3=c3*(et*uu-1)+ch+((1-K)*c3+K*ch)*mp.log(B/Zb)+2*S_*K*D**2/B
    T4=et*(1+(1-K)*(1-2*K)*et*uu); fa=M1*A**-K-K*max(et*om-uu,0)*B**-K; fb=V*Q**-K
    G1=et*f*((1-K)*S_**(1-2*g)*(X_*Y_)**-K-(1-2*K)); G2=c1*((1-K)*Z1**-K-S_*A**-K)+N1*A**(-1-K)-(1-K*om)*Z1**(-1-K)
    G3=c2*((1-K)*Z2**-K-S_*Q**-K)+N2*Q**(-1-K)+K*om*Z2**(-1-K); G4=(1-K)*c3*Z3**-K+K*om*Z3**(-1-K)-S_*c3*B**-K+2*S_*K**2*D**2*B**(-1-K)
    tol=M(10)**-55
    assert abs(G1+tau*G2+(1-2*tau)*G3+tau*G4-(xi+gg))<tol*(1+abs(xi))*100, 'groups'
    bad['g1']+=G1<K*T4*(tau*fa+(1-2*tau)*fb)-tol; bad['g2']+=abs(G2-(2/A0-1/z+K*T1))>tol*(1+1/A+1/Z1); bad['g3']+=G3<1/Q0+K*T2-tol*(1+1/Q); bad['g4']+=G4<K*B**-K*T3-tol*(1+B**-K)
    W0=tau*(2/A0-1/z)+(1-2*tau)/Q0
    assert abs(W0-(tau*(om+2*(Sg-uu))/(A0*z)+(1-2*tau)/Q0))<tol*(1+1/Q0+1/z)
    sl=((xi+gg)-W0)/K-(tau*(T1+B**-K*T3+T4*fa)+(1-2*tau)*(T2+T4*fb)); minsl=min(minsl,sl); bad['low']+=sl<-M(10)**-40*(1+abs(T1)+abs(T2))
print(n,'points; eq:unitsone against the definition of J (finite difference at 150 digits for R_tau\'): max rel err F,X',mp.nstr(mxe,3),' G',mp.nstr(mx,3)); print('Lemma Wlow group/inequality violations',bad,'smallest slack',mp.nstr(minsl,5))
