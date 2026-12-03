"""Numerical check of the change of field in reduction_note.tex, on Example 5.3 (X < 0 in both corners).  Floating point only; not a proof.
F = (f(a,b), f(b,a)) is the logit field (S = 1).  G is the changed field: fG = (1 - wL - wU) f + wL TL + wU TU, where wL = r(a) r(b),
wU = R(a) R(b), TL = -K + arctan b and TU = K + arctan b.  G = F outside the corner squares (0,l]^2 and [u,1)^2 (in probabilities).
Run: python -I -B reduction_check.py"""
import os, sys, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
lg = lambda p: np.log(p/(1-p)); ex = lambda t: 1/(1+np.exp(-t))
M = Model('power', .005, .25, 1., .5, C=.4659)
z1, s, z3 = brentq(M.D, .5, .6), brentq(M.D, .75, .82), brentq(M.D, .84, .9)
l1, l, u, u1 = .70, .79, .80, .84                       # l' < l < sigma < u < u'
assert z1 < l1 < l < s < u < u1 < z3
A1, A, U, U1 = map(lg, (l1, l, u, u1))
def step(t): t = np.clip(t, 0, 1); return t**3*(10 - 15*t + 6*t*t)                         # C^2, increasing from 0 to 1
def dstep(t): t = np.clip(t, 0, 1); return 30*t*t*(1 - t)**2
r = lambda a: 1 - step((a - A1)/(A - A1)); dr = lambda a: -dstep((a - A1)/(A - A1))/(A - A1)
Rr = lambda a: step((a - U)/(U1 - U)); dRr = lambda a: dstep((a - U)/(U1 - U))/(U1 - U)
def f(a, b): p, q = ex(a), ex(b); return p*(1-p)*M.g(p, q)
def fb(a, b): p, q = ex(a), ex(b); return p*(1-p)*q*(1-q)*M.X(p, q)
g_ = np.linspace(-12, 12, 1201); AA, BB = np.meshgrid(g_, g_, indexing='ij')
B = float(np.abs(f(AA, BB)).max()); K = 2*B + 2          # margin: B is a grid maximum, not a proved bound
print('equilibria %.6f %.6f %.6f; l1,l,u,u1 = %s; grid max |f| = %.6f; K = %.6f' % (z1, s, z3, (l1, l, u, u1), B, K))
def fG(a, b): wl, wu = r(a)*r(b), Rr(a)*Rr(b); return (1-wl-wu)*f(a, b) + wl*(-K+np.arctan(b)) + wu*(K+np.arctan(b))
def fGb(a, b):
    wl, wu = r(a)*r(b), Rr(a)*Rr(b); TL, TU = -K+np.arctan(b), K+np.arctan(b); F_ = f(a, b)
    return (1-wl-wu)*fb(a, b) + (wl+wu)/(1+b*b) + r(a)*dr(b)*(TL-F_) + Rr(a)*dRr(b)*(TU-F_)
W = (~((AA <= A) & (BB <= A))) & (~((AA >= U) & (BB >= U)))        # outside the larger squares, where G = F
W1 = (~((AA <= A1) & (BB <= A1))) & (~((AA >= U1) & (BB >= U1)))   # outside the smaller squares, where hypothesis (b) needs X > 0
X = fb(AA, BB); print('F: grid points with df/db < 0: %d (outside the smaller squares: %d)' % ((X < 0).sum(), ((X < 0) & W1).sum())); assert not ((X <= 0) & W1).any()
Y = fGb(AA, BB); assert Y.min() > 0; print('G: grid points with dfG/db <= 0: %d;  smallest dfG/db = %.3e' % ((Y <= 0).sum(), Y.min()))
h = 1e-6; i = np.random.default_rng(0).uniform(-6, 6, (2, 20000)); num = (fG(i[0], i[1]+h) - fG(i[0], i[1]-h))/(2*h)
print('derivative formula against differences: largest error %.1e' % np.abs(num - fGb(i[0], i[1])).max())
print('G = F outside the squares: largest difference %.1e' % np.abs(fG(AA, BB) - f(AA, BB))[W].max())
d = np.linspace(-30, A, 20001); e = np.linspace(U, 30, 20001)
print('diagonal of G: max on (0,l] %.3e (negative); min on [u,1) %.3e (positive)' % (fG(d, d).max(), fG(e, e).min()))
def far(field, th, T=3e7):
    """State at time T, or when a logit first reaches +-25 (only G's trajectories do that)."""
    ev = lambda t, y: 25 - np.abs(y).max(); ev.terminal = True
    q = solve_ivp(lambda t, y: [float(field(y[0], y[1])), float(field(y[1], y[0]))], (0, T), th, events=ev, method='LSODA', rtol=1e-9, atol=1e-11)
    assert q.status >= 0; return q.y[:, -1], q.status
N = 20; same = tot = 0; cnt = {1: 0, -1: 0}
for a in range(N):
    for b in range(N):
        th = [float(lg((a+.5)/N)), float(lg((b+.5)/N))]; (x, sx), (y, sy) = far(f, th), far(fG, th); tot += 1
        assert sx == 0 and sy == 1
        kF = -1 if np.abs(ex(x) - z1).max() < 1e-3 else 1 if np.abs(ex(x) - z3).max() < 1e-3 else 0
        kG = -1 if y.max() <= A1 else 1 if y.min() >= U1 else 0      # inside a smaller square, where G's limit is known
        assert kF and kG, (th, ex(x), y); same += kF == kG; cnt[kF] += 1
assert same == tot; print('full limits: %d of %d starts agree (F: %d to z1, %d to z3; G: to (0,0) or (1,1))' % (same, tot, cnt[-1], cnt[1]))
print('could G keep (z1,z1) as an equilibrium?  That needs g(z1, l) > 0 for the square (0,l]^2; here g(z1, l) = %.5f' % M.g(z1, l))
