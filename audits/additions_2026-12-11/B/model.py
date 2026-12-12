"""Shared model for the basins_open scripts.

Learning field of the two-agent CPT game with sharing contract tau, written for a general
probability weighting function w. Conventions follow proofs_lottery_sharing.tex with S=1:

  g(x,y) = d/dx J(x,y)  (x = own probability of A, y = partner's),
  J = tau w(Q1) + (1-2tau) w(Q2) + tau w(Q3) + r(xy),
  Q3 = rho x y + (1-x)(1-y),  Q2 = Q3 + eta (1-x) y,  Q1 = Q2 + eta x (1-y),
  r(s) = C rho^gam s^gam            (power weighting, coefficient C), or
  r(s) = (G-1) w(rho s) - lam L w((1-rho) s)   (general w, payoffs with S=1).

X(x,y) = d/dy g(x,y) is the cross-partial; D(z) = z g(z,z) is the weighted diagonal drift.
Dynamics: in logit coordinates  d theta_i/dt = p_i (1-p_i) g(p_i, p_j).

Every function takes a namespace `m` (math or mpmath) so the same code runs in double or
arbitrary precision.
"""
import math

# ---------------------------------------------------------------- weighting families
def wfuncs(fam, par, m=math):
    """Return (w, w1, w2): w and its first two derivatives on (0,1)."""
    if fam == 'power':
        g = par
        return (lambda q: q**g,
                lambda q: g*q**(g-1),
                lambda q: g*(g-1)*q**(g-2))
    if fam == 'prelec':
        a = par
        def w(q):
            u = -m.log(q); return m.exp(-u**a)
        def w1(q):
            u = -m.log(q); return a*u**(a-1)*m.exp(-u**a)/q
        def w2(q):
            u = -m.log(q)
            return -(w1(q)/q)*(1 + (a-1)/u - a*u**(a-1))
        return w, w1, w2
    if fam == 'mix':     # w = b q^c + (1-b) q, finite slope at 1
        b, c = par
        return (lambda q: b*q**c + (1-b)*q,
                lambda q: b*c*q**(c-1) + (1-b),
                lambda q: b*c*(c-1)*q**(c-2))
    raise ValueError(fam)


class Model:
    """fam in {'power','prelec','mix'}.  For 'power' pass C (risky coefficient);
    otherwise pass payoffs (G, L, lam) with S = 1."""
    def __init__(self, fam, par, rho, eta, tau, C=None, G=None, L=None, lam=None, m=math):
        self.fam, self.par, self.rho, self.eta, self.tau, self.m = fam, par, rho, eta, tau, m
        self.w, self.w1, self.w2 = wfuncs(fam, par, m)
        self.C, self.G, self.L, self.lam = C, G, L, lam
        if fam == 'power':
            assert C is not None
        else:
            assert G is not None

    # cumulative probabilities and their partial derivatives
    def Qs(self, x, y):
        r, e = self.rho, self.eta
        Q3 = r*x*y + (1-x)*(1-y); Q2 = Q3 + e*(1-x)*y; Q1 = Q2 + e*x*(1-y)
        return Q1, Q2, Q3

    def dQx(self, y):   # d/dx of (Q1,Q2,Q3); depends on y only
        r, e = self.rho, self.eta
        d2 = r*y - (1 - y + e*y); return d2 + e*(1-y), d2, d2 + e*y

    def dQy(self, x):   # d/dy of (Q1,Q2,Q3); depends on x only
        r, e = self.rho, self.eta
        d3 = r*x - (1-x); d2 = d3 + e*(1-x); return d2 - e*x, d2, d3

    # risky part
    def r(self, s):
        if self.fam == 'power':
            return self.C*self.rho**self.par*s**self.par
        return (self.G-1)*self.w(self.rho*s) - self.lam*self.L*self.w((1-self.rho)*s)

    def rp(self, s):    # r'(s)
        if self.fam == 'power':
            g = self.par; return self.C*g*self.rho**g*s**(g-1)
        r = self.rho
        return (self.G-1)*r*self.w1(r*s) - self.lam*self.L*(1-r)*self.w1((1-r)*s)

    def srp_prime(self, s):   # d/ds [ s r'(s) ]
        if self.fam == 'power':
            g = self.par; return self.C*g*g*self.rho**g*s**(g-1)
        r = self.rho
        f = lambda c: c*(self.w1(c*s) + c*s*self.w2(c*s))
        return (self.G-1)*f(r) - self.lam*self.L*f(1-r)

    # objective, gradient, cross-partial
    def J(self, x, y):
        t = self.tau; Q1, Q2, Q3 = self.Qs(x, y)
        return t*self.w(Q1) + (1-2*t)*self.w(Q2) + t*self.w(Q3) + self.r(x*y)

    def g(self, x, y):
        t = self.tau; Q1, Q2, Q3 = self.Qs(x, y); d1, d2, d3 = self.dQx(y)
        return (y*self.rp(x*y) + (1-2*t)*d2*self.w1(Q2)
                + t*(d1*self.w1(Q1) + d3*self.w1(Q3)))

    def Vx(self, x, y):   # non-risky part of g
        t = self.tau; Q1, Q2, Q3 = self.Qs(x, y); d1, d2, d3 = self.dQx(y)
        return (1-2*t)*d2*self.w1(Q2) + t*(d1*self.w1(Q1) + d3*self.w1(Q3))

    def X(self, x, y):
        t, r, e = self.tau, self.rho, self.eta
        b = 1 - e + r
        Q = self.Qs(x, y); dx = self.dQx(y); dy = self.dQy(x)
        ddy = (b - e, b, b + e)          # d/dy of d_k
        a = (t, 1-2*t, t)
        nr = sum(a[k]*(ddy[k]*self.w1(Q[k]) + dx[k]*dy[k]*self.w2(Q[k])) for k in range(3))
        return self.srp_prime(x*y) + nr

    def D(self, z):
        return z*self.g(z, z)

    def gx(self, x, y, h=None):   # d/dx g, by central difference (used only for checks)
        h = h or (1e-6 if self.m is math else self.m.mpf(10)**(-self.m.mp.dps//3))
        return (self.g(x+h, y) - self.g(x-h, y))/(2*h)

    # logit-coordinate field
    def F(self, th):
        m = math
        p1 = 1/(1+m.exp(-th[0])); p2 = 1/(1+m.exp(-th[1]))
        return [p1*(1-p1)*self.g(p1, p2), p2*(1-p2)*self.g(p2, p1)]


def diag_zeros(M, n=20000, lo=1e-6, hi=1-1e-6, logscale=True):
    """Sign-change scan of D plus bisection. Returns list of (z, pattern) where pattern is
    '+-' (sink), '-+' (saddle). Touching zeros are NOT found by this scan."""
    if logscale:
        zs = sorted(set([lo*(hi/lo)**(i/n) for i in range(n+1)] + [1-(1-hi)*((1-lo)/(1-hi))**(i/n) for i in range(n+1)]))
    else:
        zs = [lo + (hi-lo)*i/n for i in range(n+1)]
    v = [M.D(z) for z in zs]
    out = []
    for i in range(len(zs)-1):
        if v[i] == 0 or v[i]*v[i+1] < 0:
            a, b = zs[i], zs[i+1]
            for _ in range(100):
                c = (a+b)/2
                if M.D(a)*M.D(c) <= 0: b = c
                else: a = c
            out.append(((a+b)/2, '+-' if v[i] > 0 else '-+'))
    return out, v[0] > 0, v[-1] > 0
