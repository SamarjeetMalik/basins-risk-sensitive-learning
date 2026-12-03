"""From the definition only: J/S = C (rho x y)^g + tau Q1^g + (1-2tau) Q2^g + tau Q3^g (the q_- term does not depend on the cross derivative? see below).
Q3 = rho x y + (1-x)(1-y), Q2 = Q3 + eta (1-x) y, Q1 = Q2 + eta x (1-y).   X = d2(J/S)/dxdy, D(s) = dJ/dx at (s,s), R_tau: D = g rho^g s^(2g-1) (C - R_tau).
Derivatives are exact: each Q is bilinear, so I use a 2-variable truncated Taylor algebra (value, dx, dy, dxy)."""
import mpmath as mp
class T:
    def __init__(s,v,x=0,y=0,xy=0): s.v,s.x,s.y,s.xy=[mp.mpf(t) for t in (v,x,y,xy)]
    def __add__(a,b):
        b=b if isinstance(b,T) else T(b); return T(a.v+b.v,a.x+b.x,a.y+b.y,a.xy+b.xy)
    __radd__=__add__
    def __neg__(a): return T(-a.v,-a.x,-a.y,-a.xy)
    def __sub__(a,b): return a+(-b if isinstance(b,T) else T(-b))
    def __rsub__(a,b): return T(b)+(-a)
    def __mul__(a,b):
        b=b if isinstance(b,T) else T(b); return T(a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y,a.xy*b.v+a.x*b.y+a.y*b.x+a.v*b.xy)
    __rmul__=__mul__
    def pow(a,g):
        p0=a.v**g; p1=g*a.v**(g-1); p2=g*(g-1)*a.v**(g-2)
        return T(p0,p1*a.x,p1*a.y,p1*a.xy+p2*a.x*a.y)
def J(x,y,g,tau,eta,rho,C,a=None,b=None):
    X=T(x,1,0,0); Y=T(y,0,1,0)
    A=T(a if a is not None else 1-x,-1,0,0); B=T(b if b is not None else 1-y,0,-1,0)
    Q3=rho*(X*Y)+A*B; Q2=Q3+eta*(A*Y); Q1=Q2+eta*(X*B)
    return C*((rho*(X*Y)).pow(g))+tau*Q1.pow(g)+(1-2*tau)*Q2.pow(g)+tau*Q3.pow(g)
def R(s,g,tau,eta,rho,d=None):
    """C that makes the own-derivative vanish at (s,s)"""
    d=d if d is not None else 1-s
    j=J(s,s,g,tau,eta,rho,mp.mpf(0),d,d); return -j.x/(g*rho**g*s**(2*g-1))
