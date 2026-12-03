"""Formulas for gamma in (0, 1/2], units rho = eta^2 om, delta = eta u, a = eta al, b = eta be (any eta in (0, 1]).
F_R = eta^(1-2k) Fh, G_R = eta^(-2k) Gh, X/(S gamma) = eta^(-2k) Xh, Gh = eta (1-2 gamma) Fh + s E, E = -dFh/du."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ends_fixed_gamma'))
import common as C
mp = C.mp; M_ = mp.mpf
def parts(g, eta, om, u):
    k = 1-g; s = 1-eta*u; rho = eta*eta*om
    A = om*s*s+2*s*u+u*u; B = om*s*s+u*u; Q = om*s*s+s*u+u*u
    M = s*(1-eta*om)+(1-eta)*u; V = s*(1-eta*om)+u; m3 = u-eta*om*s; Qu = 2*V-s-eta*u
    c1, c2, c3 = 1+rho-2*eta, 1+rho-eta, 1+rho
    Fa = M*A**-k+m3*B**-k; Fb = V*Q**-k
    Ea = 2*k*M*M*A**(-1-k)-c1*A**-k-c3*B**-k+2*k*m3**2*B**(-1-k); Eb = k*V*Qu*Q**(-1-k)-c2*Q**-k
    return s, Fa, Fb, Ea, Eb
def FGE(g, tau, eta, om, u):
    s, Fa, Fb, Ea, Eb = parts(g, eta, om, u); F = tau*Fa+(1-2*tau)*Fb; E = tau*Ea+(1-2*tau)*Eb
    return F, eta*(1-2*g)*F+s*E, E, s
def Xh(g, tau, eta, om, F, s, al, be):
    k = 1-g; x = 1-eta*al; y = 1-eta*be; rho = eta*eta*om
    Z3 = om*x*y+al*be; Z2 = Z3+al*y; Z1 = Z2+x*be
    return (eta*g*s**(1-2*g)*F*(x*y)**-k+tau*(-k*(1-om)*Z1**(-1-k)+g*(1+rho-2*eta)*Z1**-k)
            +(1-2*tau)*(k*om*Z2**(-1-k)+g*(1+rho-eta)*Z2**-k)+tau*(k*om*Z3**(-1-k)+g*(1+rho)*Z3**-k))
def scaled_E(g, eta, b, h):
    """(b, h): u = b h, om s^2 = b^2 (1-h^2).  Returns (A^(1+k) Ea, Q^(1+k) Eb) in the form used near b = 0."""
    k = 1-g; s = 1-eta*b*h; om = b*b*(1-h*h)/(s*s); u = b*h; rho = eta*eta*om
    A = b*(b+2*s*h); Q = b*(b+s*h); M = s*(1-eta*om)+(1-eta)*u; V = s*(1-eta*om)+u; Qu = 2*V-s-eta*u
    TA = 2*k*M*M-(1+rho-2*eta)*A-(b+2*s*h)**(2*k)*A**(1-k)*((1+rho)-2*k*(h-eta*b*(1-h*h)/s)**2)
    return om, u, TA, k*V*Qu-(1+rho-eta)*Q, A, Q
