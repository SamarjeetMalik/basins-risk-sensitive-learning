# prop:upper from the definition J/S = C (rho x y)^g + tau Q1^g + (1-2 tau) Q2^g + tau Q3^g only, with mpmath.iv (60 digits) and nilpotent arithmetic:
# numbers c0 + cx X + cy Y + cxy XY with X^2 = Y^2 = 0, whose coefficients at (x+X, y+Y) are exactly the first and mixed derivatives.
from mpmath import iv
iv.dps=60
class N:
    def __init__(s,*c): s.c=[iv.mpf(z) for z in c]
    def __add__(a,b): b=b if isinstance(b,N) else N(b,0,0,0); return N(*[p+q for p,q in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return N(*[-p for p in a.c])
    def __sub__(a,b): return a+(-b if isinstance(b,N) else N(-iv.mpf(b),0,0,0))
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,N): b=N(b,0,0,0)
        (p,q,r,s),(t,u,v,w)=a.c,b.c; return N(p*t,p*u+q*t,p*v+r*t,p*w+s*t+q*v+r*u)
    __rmul__=__mul__
    def pow(a,e):
        p,q,r,s=a.c; f=lambda k:iv.exp(k*iv.log(p)); return N(f(e),e*f(e-1)*q,e*f(e-1)*r,e*f(e-1)*s+e*(e-1)*f(e-2)*q*r)
g=iv.mpf('1e-6'); t=iv.mpf('0.5'); eta=iv.mpf(1); rho=iv.mpf('0.3038'); s=iv.mpf('0.84644')
def J(x,y,C):
    q3=rho*(x*y)+(1-x)*(1-y); q2=q3+eta*((1-x)*y); q1=q2+eta*(x*(1-y))
    return C*(rho*(x*y)).pow(g)+t*q1.pow(g)+(1-2*t)*q2.pow(g)+t*q3.pow(g)
# C = R_tau(s): dJ/dx(s,s) = C g rho^g s^(2g-1) + d/dx(rest) = 0
x=N(s,1,0,0); y=N(s,0,1,0); rest=J(x,y,iv.mpf(0)).c
C=-rest[1]/(g*iv.exp(g*iv.log(rho)+(2*g-1)*iv.log(s)))
# R'(s): D(z) = z dJ/dx(z,z) = g rho^g z^(2g) (C - R(z)), so D'(s) = -g rho^g s^(2g) R'(s) at a zero, D'(s) = s (J_xx + J_xy)(s,s).
def second_xx(C):                                             # J_xx: put both nilpotents in x (x + X + Y): coefficient of XY is J_xx
    return J(N(s,1,1,0),N(s,0,0,0),C).c[3]
Jxy=J(x,y,C).c[3]; Dp=s*(second_xx(C)+Jxy); Rp=-Dp/(g*iv.exp(g*iv.log(rho)+2*g*iv.log(s)))
Xv=J(N(s,1,0,0),N(1,0,1,0),C).c[3]/g; Xw=J(N(1,1,0,0),N(s,0,1,0),C).c[3]/g
n=lambda v:'[%s, %s]'%(iv.nstr(v,14),'') if False else str(v)[:110]
print('C =',n(C),' C > 0:',C.a>0); print("R'(s) =",n(Rp)," R' < 0:",Rp.b<0); print('X/(S gamma) at (s,1) =',n(Xv),' in (0.2335001, 0.2335002):',Xv.a>iv.mpf('0.2335001').b and Xv.b<iv.mpf('0.2335002').a); print('X/(S gamma) at (1,s) =',n(Xw))
FR=C*iv.exp(g*iv.log(rho)+(2*g-1)*iv.log(s)); GR=Rp*iv.exp(g*iv.log(rho)+2*g*iv.log(s)); print('F_R =',n(FR),FR.a>iv.mpf('0.3731').b,' G_R =',n(GR),GR.b<-iv.mpf('5e-5').a)
