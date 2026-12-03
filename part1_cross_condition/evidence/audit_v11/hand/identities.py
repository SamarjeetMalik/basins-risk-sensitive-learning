"""Independent identities from J (nothing imported from the authors).  60 digits, derivatives by mp.diff.
J/S = tau Q1^g + (1-2tau) Q2^g + tau Q3^g + C rho^g (x y)^g  (agent 1 = x; risky term as in lem:coop)."""
import random, sys
from mpmath import mp, mpf, diff
mp.dps = 60; R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); n = int(sys.argv[2]) if len(sys.argv) > 2 else 400
U = lambda a=0, b=1: mpf(a) + (mpf(b)-mpf(a))*mpf(R.random())
def Qs(x, y, rho, eta):
    q3 = rho*x*y+(1-x)*(1-y); q2 = q3+eta*(1-x)*y; return q2+eta*x*(1-y), q2, q3
def J(x, y, g, t, eta, rho, C):
    a, b, c = Qs(x, y, rho, eta); return t*a**g+(1-2*t)*b**g+t*c**g+C*rho**g*(x*y)**g
worst = {}
def chk(nm, a, b):
    e = abs(a-b)/max(abs(a), abs(b), mpf(10)**-20); worst[nm] = max(worst.get(nm, 0), e)
for it in range(n):
    g, t, eta, rho, s = U(.01, .99), U(0, .5), U(.02, 1), U(.001, .99), U(.02, .98)
    if it % 5 == 0: t = mpf(0)
    if it % 5 == 1: t = mpf(1)/2
    if it % 7 == 0: eta = mpf(1)
    k = 1-g; P = 1-2*g
    # R_tau: C making dJ/dx = 0 on the diagonal at s
    def Rt(s_): return -diff(lambda x: J(x, s_, g, t, eta, rho, 0), s_)/(g*rho**g*s_**(2*g-1))
    dl = 1-s; A = rho*s*s+2*eta*s*dl+dl*dl; B = rho*s*s+dl*dl; Q = rho*s*s+eta*s*dl+dl*dl
    m1 = (eta-rho)*s+(1-eta)*dl; m3 = dl-rho*s; V = dl+(eta-rho)*s
    F = t*(m1*A**-k+m3*B**-k)+(1-2*t)*V*Q**-k
    r = Rt(s); chk('R=s^(1-2g)rho^-g F', r, s**(1-2*g)*rho**-g*F)
    # odds form
    f = lambda p: t*(((eta-rho)+(1-eta)*p)*(rho+2*eta*p+p*p)**-k+(p-rho)*(rho+p*p)**-k)+(1-2*t)*(p+eta-rho)*(rho+eta*p+p*p)**-k
    p = dl/s; chk('R rho^g = f(p)', r*rho**g, f(p))
    D3 = (1-2*k)*dl**2+2*k*rho*dl*s+rho*s*s
    D2 = (1-2*k)*dl**2+(eta*(1-3*k)+2*k*rho)*dl*s+(rho-k*eta*(eta-rho))*s*s
    D1 = (1-eta)*(1-2*k)*dl**2+2*(eta*(1-eta)*(1-k)-k*(eta-rho))*dl*s+((1-eta)*rho-2*k*eta*(eta-rho))*s*s
    T = t*(D1*A**(-1-k)+D3*B**(-1-k))+(1-2*t)*D2*Q**(-1-k)
    chk("f'(p) = s^(2k) T", diff(f, p), s**(2*k)*T)
    G = -T                                                            # R' = s^(-2g) rho^-g G_R
    chk("R' = -s^(-2g) rho^-g T", diff(lambda z: z**(1-2*g)*rho**-g*(t*(((eta-rho)*z+(1-eta)*(1-z))*(rho*z*z+2*eta*z*(1-z)+(1-z)**2)**-k+((1-z)-rho*z)*(rho*z*z+(1-z)**2)**-k)+(1-2*t)*((1-z)+(eta-rho)*z)*(rho*z*z+eta*z*(1-z)+(1-z)**2)**-k), s), s**(-2*g)*rho**-g*G)
    # paper's eq:Gell in l units
    l = rho**mpf('.5'); e = eta/l; z = dl/l; a_, b_, q_ = s*s+2*e*s*z+z*z, s*s+z*z, s*s+e*s*z+z*z; Vl = z+(e-l)*s
    Ga = a_**(-1-k)*(2*k*s*(e*e-1)+P*(1-e*l)*a_)-b_**(-1-k)*(2*k*s-P*b_)
    Gb = q_**(-1-k)*(k*s*(Vl**2-1)-(g-k*l*Vl)*q_)
    chk('eq:Gell', G, l**(-2*k)*(t*Ga+(1-2*t)*Gb))
    v = 1/z; d = l*z                                                  # S2 form: z^(2k) G
    A2 = (s*v)**2+2*e*s*v+1; B2 = (s*v)**2+1; Q2_ = (s*v)**2+e*s*v+1; W = 1+(e-l)*s*v
    G2 = t*(A2**-k*(2*k*s*v*v*(e*e-1)/A2+P*(1-e*l))-B2**-k*(2*k*s*v*v/B2-P))+(1-2*t)*Q2_**-k*(k*s*(W*W-v*v)/Q2_-(g-k*(d*W)))
    chk('S2 form', z**(2*k)*(t*Ga+(1-2*t)*Gb), G2)
    # eta units: hat F, E, hat G (eq:unitslow)
    om = rho/eta**2; u = dl/eta
    def Fh(u_):
        s_ = 1-eta*u_; M = s_*(1-eta*om)+(1-eta)*u_; m = u_-eta*om*s_; V_ = s_*(1-eta*om)+u_
        return t*(M*(om*s_**2+2*s_*u_+u_**2)**-k+m*(om*s_**2+u_**2)**-k)+(1-2*t)*V_*(om*s_**2+s_*u_+u_**2)**-k
    c1, c2, c3 = 1+rho-2*eta, 1+rho-eta, 1+rho
    M = s*(1-eta*om)+(1-eta)*u; m = u-eta*om*s; V_ = s*(1-eta*om)+u; Qu = 2*V_-s-eta*u
    aa, bb, qq = om*s*s+2*s*u+u*u, om*s*s+u*u, om*s*s+s*u+u*u
    E = t*(2*k*M*M*aa**(-1-k)-c1*aa**-k-c3*bb**-k+2*k*m*m*bb**(-1-k))+(1-2*t)*(k*V_*Qu*qq**(-1-k)-c2*qq**-k)
    chk('E=-dF/du', E, -diff(Fh, u)); chk('F_R=eta^(1-2k)Fh', F, eta**(1-2*k)*Fh(u)); chk('G hat', G*eta**(2*k), eta*P*Fh(u)+s*E)
    # T1/T2 form
    Wq = s*(1-eta*om)+u
    Gt = t*(aa**-k*(2*k*s*(1-om)/aa+P*(1-eta))-bb**-k*(2*k*s*om/bb-P))+(1-2*t)*qq**-k*(k*s*(Wq**2-om)/qq-(g-k*eta*Wq))
    chk('T1/T2 form', G*eta**(2*k), Gt)
    # N1 identities
    b = bb**mpf('.5'); h = u/b; TAq = 2*k*M*M-c1*aa-(b+2*s*h)**(2*k)*aa**(1-k)*(c3-2*k*(m/b)**2)
    chk('N1 Ea', aa**(1+k)*(2*k*M*M*aa**(-1-k)-c1*aa**-k-c3*bb**-k+2*k*m*m*bb**(-1-k)), TAq)
    # X
    x, y = U(.02, 1), U(.02, 1)
    if it % 3 == 0: x = mpf(1)
    C = r; X = diff(lambda a, b: J(a, b, g, t, eta, rho, C), (x, y), (1, 1))/g
    q1, q2, q3 = Qs(x, y, rho, eta)
    X0 = g*F*s**(1-2*g)*(x*y)**-k+sum(w*(k*v_+g*c*q)*q**(-1-k) for w, v_, c, q in ((t, rho-eta**2, c1, q1), (1-2*t, rho, c2, q2), (t, rho, c3, q3)))
    chk('X formula', X, X0)
    # far-point formulas, both orders
    ar = 1-min(x, y); o = max(x, y); Hh = ar*l; rr = l/ar; zc = (1-o)/l; e1 = e
    q3h = rr*(1-ar)*o+zc
    if x <= y: q2h = q3h+e*o; q1h = q2h+e*rr*zc*(1-ar)
    else: q2h = q3h+e*rr*zc*(1-ar); q1h = q2h+e*o
    chk('far q1', q1, Hh*q1h); chk('far q2', q2, Hh*q2h); chk('far q3', q3, Hh*q3h)
    T1 = k*(t*(1-e*e)*q1h**(-1-k)+(1-2*t)*q2h**(-1-k)+t*q3h**(-1-k)); T2 = t*c1*q1h**-k+(1-2*t)*c2*q2h**-k+t*c3*q3h**-k
    S0 = X0-g*F*s**(1-2*g)*(x*y)**-k
    if rr < 100: chk('far sum', S0, Hh**g*T1/ar**2+g*Hh**-k*T2)
    if T1 > 0 and T2 > 0:
        assert S0 >= T2**g*(T1/ar**2)**k*k**-k*(1-mpf(10)**-40), 'AM-GM'            # my replacement for eq:twocase (all H > 0)
        worst['amgm n'] = worst.get('amgm n', 0)+1
for a, b in worst.items(): print(f'{a:28s}', mp.nstr(b, 3))
