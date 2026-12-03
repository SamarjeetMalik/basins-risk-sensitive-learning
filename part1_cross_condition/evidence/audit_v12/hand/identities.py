# From the definition J/S = C (rho x y)^g + tau Q1^g + (1-2tau) Q2^g + tau Q3^g: derive R_tau, F_R, G_R, X by numerical differentiation (60 digits) and compare
# every formula of the new subsection with them.
import mpmath as mp, random
mp.mp.dps=60; random.seed(2026); U=random.random
def Qs(x,y,rho,eta):
    q3=rho*x*y+(1-x)*(1-y); q2=q3+eta*(1-x)*y; return q2+eta*x*(1-y),q2,q3
def J(x,y,C,g,t,eta,rho):
    q1,q2,q3=Qs(x,y,rho,eta); return C*(rho*x*y)**g+t*q1**g+(1-2*t)*q2**g+t*q3**g
err={}; n=0
def cmp(name,a,b):
    e=abs(a-b)/(1+abs(a)); err[name]=max(err.get(name,0),e)
def Rtau(s,g,t,eta,rho):   # C that makes dJ/dx(s,s) = 0: only J with C=0 is differentiated
    d=mp.diff(lambda x:J(x,s,0,g,t,eta,rho),s); return -d/(g*rho**g*s**(2*g-1))
for it in range(400):
    g=mp.mpf(U())*(.5 if U()<.8 else .05); t=mp.mpf(.5*U()) if U()<.7 else mp.mpf(random.choice([0,.5])); eta=mp.mpf(U()) if U()<.8 else mp.mpf(1); rho=mp.mpf(U())**2; s=mp.mpf(.02+.97*U()); k=1-g; d=1-s
    if rho<1e-4: continue
    n+=1
    Rf=lambda z:Rtau(z,g,t,eta,rho); Rv=Rf(s)
    FR=Rv*rho**g*s**(2*g-1); GR=mp.diff(Rf,s,h=mp.mpf(10)**-20)*rho**g*s**(2*g)
    for (Ru,E,lam) in ((rho/eta**2,eta/eta,eta),(mp.mpf(1),eta/mp.sqrt(rho),mp.sqrt(rho)),(rho,eta,mp.mpf(1))):
        u=d/lam; A=Ru*s*s+2*E*s*u+u*u;B=Ru*s*s+u*u;Q=Ru*s*s+E*s*u+u*u;V=u+(E-lam*Ru)*s;c2=1+rho-eta;P=1-2*g
        Jv=2*t*((E*E-Ru)*A**(-1-k)-Ru*B**(-1-k))+(1-2*t)*Q**(-1-k)*(V*V-Ru-c2*Q)
        G=P*(t*((1-eta)*A**-k+B**-k)+(1-2*t)*Q**-k)+k*s*Jv
        cmp('eq:GJ (G_R = lam^-2k G)',GR,lam**(-2*k)*G)
        Fh=t*((s*(E-lam*Ru)+(1-eta)*u)*A**-k+(u-lam*Ru*s)*B**-k)+(1-2*t)*V*Q**-k
        cmp('F_R = lam^(1-2k) F',FR,lam**(1-2*k)*Fh)
        Gb2=Q**(-1-k)*(k*V*(E*s+2*u)-Q); cmp('audit form of G_b',Gb2,P*Q**-k+k*s*Q**(-1-k)*(V*V-Ru-c2*Q))
        x,y=mp.mpf(.02+.97*U()),mp.mpf(.02+.97*U()); al,be=(1-x)/lam,(1-y)/lam
        Z3=Ru*x*y+al*be;Z2=Z3+E*al*y;Z1=Z2+E*x*be
        Xp=g*lam*Fh*s**(1-2*g)*(x*y)**-k+t*(k*(Ru-E*E)+g*(1+rho-2*eta)*Z1)*Z1**(-1-k)+(1-2*t)*(k*Ru+g*c2*Z2)*Z2**(-1-k)+t*(k*Ru+g*(1+rho)*Z3)*Z3**(-1-k)
        Xd=mp.diff(lambda a,b:J(a,b,Rv,g,t,eta,rho),(x,y),(1,1))/g
        cmp('eq:Xunits',lam**(2*k)*Xd,Xp)
    l=mp.sqrt(rho);e=eta/l;p=d/s;r=p/l;w=1+l*r;a=1+2*e*r+r*r;b=1+r*r;q=1+e*r+r*r
    f=lambda p:t*((eta-rho+(1-eta)*p)/(rho+2*eta*p+p*p)**k+(p-rho)/(rho+p*p)**k)+(1-2*t)*(p+eta-rho)/(rho+eta*p+p*p)**k
    cmp('f(p) = R rho^g',Rv*rho**g,f(p))
    na=2*k*(e*e-1)*w+P*(1-e*l)*a;nb=2*k*w-P*b;nq=k*(r+e-l)*(e+2*r)-q
    psi=-t*((q/a)**(1+k)*na-(q/b)**(1+k)*nb)-(1-2*t)*nq
    cmp('psi = l^2k q^(1+k) f\'',psi,l**(2*k)*q**(1+k)*mp.diff(f,p))
    cmp('R\' sign relation G_R = -s^(-2k)... f\'',GR,-mp.diff(f,p)*s**(2*g-2))
    # SR, SZ: scaled forms
    v=1/r; wv=v*(v+l); at=v*v+2*e*v+1; bt=v*v+1; qt=v*v+e*v+1
    sr=t*(at**-k*(2*k*(e*e-1)*wv/at+P*(1-e*l))-bt**-k*(2*k*wv/bt-P))+(1-2*t)*qt**-k*(k*(1+(e-l)*v)*(e*v+2)/qt-1)
    cmp('SR form',sr,-r**(2*k)*q**(-1-k)*psi)
    # Q identities: low = 1-a
    aa=mp.mpf(.05+.9*U()); l_=aa*mp.mpf(U())/3+mp.mpf('1e-6'); rr=l_/aa; e_=mp.mpf(U())*min(3,1/l_); z=mp.mpf(4*U()); z=min(z,1/l_); c=mp.mpf(U()); H=aa*l_; rh=l_*l_; et=e_*l_
    for ver in (1,2):
        o=1-l_*z*c; x,y=(1-aa,o) if ver==1 else (o,1-aa)
        q1,q2,q3=Qs(x,y,rh,et); h3=rr*(1-aa)*o+z*c; big,sm=e_*o,e_*rr*z*c*(1-aa); h2=h3+(big if ver==1 else sm); h1=h2+(sm if ver==1 else big)
        for m,(u1,u2) in enumerate(((q1,h1),(q2,h2),(q3,h3))): cmp('Q_k = H qhat_k',u1,H*u2)
        T1=k*(t*(1-e_**2)*h1**(-1-k)+(1-2*t)*h2**(-1-k)+t*h3**(-1-k)); T2=t*(1+rh-2*et)*h1**-k+(1-2*t)*(1+rh-et)*h2**-k+t*(1+rh)*h3**-k
        X0=mp.diff(lambda a,b:J(a,b,0,g,t,et,rh),(x,y),(1,1))/g
        cmp('Q: first form',X0,H**g*T1/aa**2+g*H**-k*T2); cmp('Q: third form',X0,H**-k*(rr*T1+g*T2))
        if T1>0 and T2>0:
            m=k**-k*T2**g*(T1/aa**2)**k; Hs=k*T2/(T1/aa**2); cmp('AM-GM constant (value at its minimiser)',m,Hs**g*T1/aa**2+g*Hs**-k*T2)
            assert H**g*T1/aa**2+g*H**-k*T2>=m*(1-mp.mpf(10)**-45)
print('draws',n); [print('%-45s max relative error %s'%(a,mp.nstr(b,3))) for a,b in err.items()]
