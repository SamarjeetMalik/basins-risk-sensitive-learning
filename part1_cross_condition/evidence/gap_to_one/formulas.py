"""Formulas in the units delta = kappa eta u, a = kappa eta al, b = kappa eta be, rho = kappa eta^2 om.
Everything is divided by (kappa eta^2)^(-kappa):
  F_R = eta (kappa eta^2)^-kappa f,  G_R = (kappa eta^2)^-kappa g,  X/(S gamma) = (kappa eta^2)^-kappa xi,  W = xi + g.
W = W0 + kappa W1 exactly; W1low is a lower bound of W1 (see lower_parts)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ends_fixed_gamma'))
import common as C
mp = C.mp; M = mp.mpf
def fgx(k, tau, eta, om, u, al, be):
    g_ = 1-k; s = 1-k*eta*u; x = 1-k*eta*al; y = 1-k*eta*be; rho = k*eta*eta*om
    A = om*s*s+2*s*u+k*u*u; B = om*s*s+k*u*u; Q = om*s*s+s*u+k*u*u
    M1 = (1-k*eta*om)*s+k*(1-eta)*u; V = k*u+(1-k*eta*om)*s
    f = tau*(M1*A**-k+k*(u-eta*om*s)*B**-k)+(1-2*tau)*V*Q**-k
    Au = -2*k*eta*om*s+2*s-2*k*eta*u+2*k*u; Qu = -2*k*eta*om*s+s-k*eta*u+2*k*u
    mfu = (tau*(-(1-2*eta+rho)*A**-k+M1*Au*A**(-1-k)-(1+rho)*B**-k+2*k*k*(u-eta*om*s)**2*B**(-1-k))
           +(1-2*tau)*(-(1-eta+rho)*Q**-k+V*Qu*Q**(-1-k)))           # = -f_u/kappa
    g = -eta*(1-2*k)*f+s*mfu
    Z3 = om*x*y+k*al*be; Z2 = Z3+al*y; Z1 = Z2+x*be
    xi = (g_*s**(1-2*g_)*eta*f*(x*y)**-k+tau*(-(1-k*om)*Z1**(-1-k)+g_*(1+rho-2*eta)*Z1**-k)
          +(1-2*tau)*(k*om*Z2**(-1-k)+g_*(1+rho-eta)*Z2**-k)+tau*(k*om*Z3**(-1-k)+g_*(1+rho)*Z3**-k))
    return f, g, xi
def W0(tau, om, u, S): return tau*(om+2*(S-u))/((om+2*u)*(om+S))+(1-2*tau)/(om+u)
def lower_parts(k, eta, om, u, S, q):
    """Returns (W1 lower bound at tau = 1/2 part 'a', part 'b') with W1 >= tau*a + (1-2 tau)*b.  S = al+be, q = al*be."""
    ln = mp.log; g_ = 1-k; s = 1-k*eta*u; rho = k*eta*eta*om
    l = lambda Y: (1-Y**-k)/k
    A0 = om+2*u; a1 = -eta*u*om*(1+s)-2*eta*u*u+u*u; A = A0+k*a1
    Q0 = om+u; q1 = -eta*u*om*(1+s)-eta*u*u+u*u; Q = Q0+k*q1
    e = eta*S-k*eta*eta*q; z = om+S; z1 = -om*e+q*(1-2*eta); Z1 = z+k*z1
    mu = -eta*u-eta*om*s+(1-eta)*u; M1 = 1+k*mu; al1 = -2*eta*om*s+2*u*(1-2*eta)
    n1 = s*M1*al1+2*(mu-eta*u*M1); N1 = 2+k*n1
    nu = u-eta*u-eta*om*s; V = 1+k*nu; b1 = -2*eta*om*s-2*eta*u+2*u
    n2 = s*V*b1+(nu-eta*u*V); N2 = 1+k*n2
    c1 = 1+rho-2*eta; c2 = 1+rho-eta
    T1 = c1*(-1-g_*l(Z1)+eta*u+s*l(A))+n1/A-2*a1/(A*A0)-(N1/A)*l(A)+om/Z1+z1/(Z1*z)+(1-k*om)*l(Z1)/Z1
    T2 = c2*(-1-g_*l(Z1)+eta*u+s*l(Q))+n2/Q-q1/(Q*Q0)-(N2/Q)*l(Q)
    B = om*s*s+k*u*u; Zb = om*s+k*q
    b = -(1+rho)+(1+rho)*eta*u+om/Zb+(g_*(1+rho)+k*om/Zb)*ln(B/Zb)+2*s*k*(u-eta*om*s)**2/B
    T3 = B**-k*b
    neg = max(eta*om-u, 0)
    fa = M1*A**-k-k*neg*(B**-k if neg > 0 else 0); fb = V*Q**-k
    cf = eta*(1+(1-k)*(1-2*k)*eta*u)
    return T1+T3+cf*fa, T2+cf*fb
