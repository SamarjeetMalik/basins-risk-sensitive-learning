"""Numerical checks (NOT proofs) for three of the step-1 additions: the saddle remark, the edge proposition and the sharper lemma.
(The fourth, the limit on the constant, has its own interval proof: certify_constant_limit.py.)
1. At symmetric equilibria (power and Prelec weighting): a < beta, and X(s,s) > 0 wherever D'(s) >= 0.
2. The incentive g(x,.) is continuous up to y = 1, and its slope in y just below y = 1 is X (power and Prelec weighting, eta = 0 included).
   This tests the facts the edge proposition uses, not the proposition itself.
3. Sharper lemma: X/gamma > gamma (1+gamma)/3, by minimisation (differential evolution), with the best point recomputed at 40 digits.
Fails if a group tests nothing or a value is not a number.  Run: python -I -B check_step1.py"""
import random, sys
import numpy as np
from mpmath import mp, mpf, diff, exp, log
from scipy.optimize import differential_evolution as DE
mp.dps = 40; rnd = random.Random(12); bad = []
def model(w, r, e, t, A, B):              # V + r(xy): A = (G-S)/S, B = lambda L/S
    def J(x, y):
        q3 = r*x*y + (1 - x)*(1 - y); q2 = q3 + e*(1 - x)*y; q1 = q2 + e*x*(1 - y)
        return t*w(q1) + (1 - 2*t)*w(q2) + t*w(q3) + A*w(r*x*y) - B*w((1 - r)*x*y)
    return J
power = lambda g: (lambda q: q**g); prelec = lambda a: (lambda q: exp(-(-log(q))**a))
n0 = n1 = 0; lo = mpf(10)
for i in range(600):
    g = mpf(rnd.uniform(.05, .98)); w = power(g) if i % 2 else prelec(g); r, e, t = mpf(rnd.uniform(.05, .95)), mpf(rnd.uniform(.05, 1)), mpf(rnd.uniform(0, .5)); B = mpf(rnd.uniform(.1, 3)); s = mpf(rnd.uniform(.05, .95))
    J0, J1 = model(w, r, e, t, mpf(0), B), model(w, r, e, t, mpf(1), B); g0, g1 = diff(lambda u: J0(u, s), s), diff(lambda u: J1(u, s), s)
    J = model(w, r, e, t, -g0/(g1 - g0), B)                                              # chosen so that g(s,s) = 0
    a, b = diff(J, (s, s), (2, 0)), diff(J, (s, s), (1, 1)); n0 += 1
    if not a < b: bad.append(('a < beta', i))
    if a + b >= 0:
        n1 += 1; lo = min(lo, b)
        if not b > 0: bad.append(('X(s,s) > 0', i))
print('1. symmetric equilibria:', n0, '| with D\' >= 0:', n1, '| smallest X(s,s) among those:', mp.nstr(lo, 4))
n2 = 0; w1 = w2 = mpf(0); h = mpf(10)**-10
for i in range(120):
    g = mpf(rnd.uniform(.1, .95)); w = power(g) if i % 2 else prelec(g); r, e, t = mpf(rnd.uniform(.05, .95)), mpf(rnd.choice([0, 1, rnd.random()])), mpf(rnd.uniform(0, .5)); x = mpf(rnd.uniform(.05, .95))
    J = model(w, r, e, t, mpf(rnd.uniform(.2, 5)), mpf(rnd.uniform(.1, 3))); G = lambda y: diff(lambda u: J(u, y), x); ya, yb = G(1 - h), G(1 - 3*h); at1 = G(mpf(1)); n2 += 1
    d1, d2 = abs(ya - at1)/(1 + abs(at1)), abs((ya - yb)/(2*h) - diff(J, (x, 1 - 2*h), (1, 1), h=mpf(10)**-14))/(1 + abs((ya - yb)/(2*h)))
    w1, w2 = max(w1, d1), max(w2, d2)
    if not (d1 < mpf(10)**-5 and d2 < mpf(10)**-5): bad.append(('edge', i, mp.nstr(d1, 3), mp.nstr(d2, 3)))
print('2. edge points:', n2, '| largest relative jump at y = 1:', mp.nstr(w1, 3), '| largest relative difference between the slope and X:', mp.nstr(w2, 3))
def ratio(g, t, e, r, s, x, y):
    k = 1 - g; d = 1 - s; p3 = r*s*s + d*d; P = (p3 + 2*e*s*d, p3 + e*s*d, p3); N = ((e - r)*s + (1 - e)*d, (e - r)*s + d, d - r*s); W = (t, 1 - 2*t, t)
    F = sum(a*b*p**-k for a, b, p in zip(W, N, P))
    if not F > 0: return None
    q3 = r*x*y + (1 - x)*(1 - y); q2 = q3 + e*(1 - x)*y; Q = (q2 + e*x*(1 - y), q2, q3); c = (1 + r - 2*e, 1 + r - e, 1 + r); v = (r - e*e, r, r)
    return (g*s**(1 - 2*g)*F*(x*y)**-k + sum(a*q**(-1 - k)*(k*j + g*l*q) for a, q, j, l in zip(W, Q, v, c)))/(g*(1 + g)/3)
def par(z, rg): g = rg[0] + (rg[1] - rg[0])*z[0]; t = z[1]/2; e = z[2]; r = t*e*e + (1 - t*e*e)*z[3]**3; s = z[4]; return g, t, e, r, s, s*z[5], z[6]
def f(z, a0, a1):
    g, t, e, r, s, a, b = par(z, (a0, a1))
    if not (0 < r < 1 and 0 < s < 1 and a > 0 and b > 0): return 1e3
    with np.errstate(all='ignore'): q = ratio(g, t, e, r, s, a, b), ratio(g, t, e, r, s, b, a)
    if q[0] is None: return 1e3
    if not np.isfinite(q).all():
        if len(bad) < 20: bad.append(('sharper lemma: not a number', g))
        return 1e3
    return min(q)
best = (1e9, None, None); n3 = 0
for sd in range(4):
    for rg in ((1e-3, .1), (.1, .3), (.3, .5 - 1e-9)):
        o = DE(f, [(0, 1)]*7, args=rg, seed=sd, popsize=15, maxiter=400, tol=1e-12); n3 += o.nfev
        if o.fun < best[0]: best = (o.fun, o.x, rg)
p = par([mpf(float(q)) for q in best[1]], [mpf(q) for q in best[2]]); g, t, e, r, s, a, b = p; hp = [ratio(g, t, e, r, s, a, b), ratio(g, t, e, r, s, b, a)]
hp = None if None in hp else min(hp)
print('3. evaluations:', n3, '| smallest ratio to gamma(1+gamma)/3:', best[0], '| at 40 digits:', None if hp is None else mp.nstr(hp, 9), '| (gamma, tau, eta, rho, s, x, y) =', [mp.nstr(q, 5) for q in p])
if hp is None or not hp > 1: bad.append(('sharper lemma', hp))
if min(n0, n1, n2, n3) == 0: bad.append('a group tested nothing')
print('failures:', bad); sys.exit(1 if bad else 0)
