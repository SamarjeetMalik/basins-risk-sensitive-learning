"""Checks the formulas of supplement Section S11 against the project's model (model.py), with 50 digits.  Numerical, not a proof.
 (1) theta^(2 kappa) X/gamma = gamma theta Fh s^(1-2 gamma) (xy)^(-kappa) + sum of three Z terms, for (rho_bar, eta_bar, theta) = (omega, 1, eta) and (1, e, l),
     where C = R_tau(s), Fh = theta^(2 kappa - 1) F and F = rho^gamma s^(2 gamma - 1) R_tau(s).
 (2) Q chart: X/gamma - (C term) = H^gamma Y1/a^2 + gamma H^(-kappa) Y2 exactly, with a = 1 - low, l = r a, H = a l, high = 1 - l z c.
Run: python -I -B check_sharp_formulas.py"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath
from mpmath import mp, mpf, sqrt
from model import Model
mp.dps = 50; rnd = random.Random(7); U = lambda a, b: mpf(rnd.uniform(a, b)); worst = {}; bad = []
def rec(n, e, tol):
    worst[n] = max(worst.get(n, mpf(0)), e)
    if not e <= tol: bad.append((n, mp.nstr(e, 4)))
for i in range(400):
    g, t, eta, rho = U(.01, .49), U(0, .5), U(.05, 1), U(.01, .9); s, x, y = U(.05, .95), U(.05, 1), U(.05, 1)
    M0 = Model('power', g, rho, eta, t, C=mpf(0), m=mpmath); k = 1 - g
    R = -M0.g(s, s)/(g*rho**g*s**(2*g - 1)); C = R; M = Model('power', g, rho, eta, t, C=C, m=mpmath); X = M.X(x, y)/g
    F = rho**g*s**(2*g - 1)*R
    c1, c2, c3 = 1 + rho - 2*eta, 1 + rho - eta, 1 + rho
    for name, (rb, eb, th) in (('omega,1,eta', (rho/eta**2, mpf(1), eta)), ('1,e,l', (mpf(1), eta/sqrt(rho), sqrt(rho)))):
        al, be = (1 - x)/th, (1 - y)/th; Z3 = rb*x*y + al*be; Z2 = Z3 + eb*al*y; Z1 = Z2 + eb*x*be; Fh = th**(2*k - 1)*F
        rhs = g*th*Fh*s**(1 - 2*g)*(x*y)**-k + t*(k*(rb - eb**2) + g*c1*Z1)/Z1**(1 + k) + (1 - 2*t)*(k*rb + g*c2*Z2)/Z2**(1 + k) + t*(k*rb + g*c3*Z3)/Z3**(1 + k)
        rec('(1) X in units ' + name, abs(th**(2*k)*X - rhs)/(1 + abs(rhs)), mpf(10)**-40)
    # (2) Q chart, low = x and low = y
    l = sqrt(rho); e = eta/l
    for low_is_x in (True, False):
        a = U(.2, 1); r = l/a
        if r > 1: continue
        z, c = U(0, 4.7), U(0, 1); hi_ = 1 - l*z*c
        if not 0 < hi_ <= 1: continue
        xx, yy = (1 - a, hi_) if low_is_x else (hi_, 1 - a)
        Mq = Model('power', g, rho, eta, t, C=C, m=mpmath); Xq = Mq.X(xx, yy)/g - C*g*rho**g*(xx*yy)**-k
        H = a*l; o = hi_; q3 = r*(1 - a)*o + z*c; big = e*o; small = e*r*z*c*(1 - a)
        q2 = q3 + (big if low_is_x else small); q1 = q2 + (small if low_is_x else big)
        Y1 = k*(t*(1 - e*e)*q1**(-1 - k) + (1 - 2*t)*q2**(-1 - k) + t*q3**(-1 - k)); Y2 = t*c1*q1**-k + (1 - 2*t)*c2*q2**-k + t*c3*q3**-k
        rhs = H**g*Y1/a**2 + g*H**-k*Y2
        rec('(2) Q chart, low = ' + ('x' if low_is_x else 'y'), abs(Xq - rhs)/(1 + abs(rhs)), mpf(10)**-40)
for n_, v in worst.items(): print('largest error %-34s %s' % (n_, mp.nstr(v, 3)))
print('PROBLEMS:', bad[:4] if bad else 'none'); sys.exit(1 if bad else 0)
