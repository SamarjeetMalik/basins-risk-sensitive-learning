"""Numbers quoted in the main text that no other script produces. Floating-point evidence only. Needs numpy and scipy.
Run: python paper_numbers.py   (about a minute; output saved in paper_numbers.out)"""
import os, sys, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar
lg = lambda p: math.log(p/(1-p)); ex = lambda t: 1/(1+np.exp(-t))
mk = lambda t, C=.4: Model('power', .25, .5, 1., t, C=C)
def zeros(M, n=20000, lo=1e-4, hi=1-1e-7):
    z = 1/(1+np.exp(-np.linspace(lg(lo), lg(hi), n))); d = np.array([M.D(v) for v in z])
    return [round(brentq(M.D, z[i], z[i+1], xtol=1e-14), 5) for i in range(n-1) if d[i]*d[i+1] < 0]
def grid(M, s, N=20):
    """count starts ending in (s,1)^2 [-> (1,1)] or in (0,s)^2 [-> lower limit]"""
    up = lo = 0
    for i in range(N):
        for j in range(N):
            th = [lg((i+.5)/N), lg((j+.5)/N)]
            e1 = lambda t, y: min(y)-lg(s)-1e-9; e2 = lambda t, y: max(y)-lg(s)+1e-9
            if e1(0, np.array(th)) > 0: up += 1; continue
            if e2(0, np.array(th)) < 0: lo += 1; continue
            e1.terminal = e2.terminal = True
            q = solve_ivp(lambda t, y: M.F(y), (0, 1e7), th, events=(e1, e2), method='LSODA', rtol=1e-9, atol=1e-11)
            if len(q.t_events[0]): up += 1
            elif len(q.t_events[1]): lo += 1
            else: print('unresolved', i, j)
    return up, lo

print('== example of the introduction (gamma=1/4, rho=1/2, eta=1, C=0.4)')
for t in (0, .25, .2994, .2995, .2999, .3, .301, .35, .4545, .455): print('  tau=%.4f  zeros of D: %s   D near 1: %s' % (t, zeros(mk(t)), '+' if mk(t).D(1-1e-6) > 0 else '-'))
R = lambda z, t: mk(t, 0.).g(z, z)/(-.25*.5**.25*z**(2*.25-1))
def peak(t): m = minimize_scalar(lambda z: -R(z, t), bounds=(.2, .7), method='bounded', options=dict(xatol=1e-12)); return m.x, -m.fun
print('  merger: tau = %.5f' % brentq(lambda t: peak(t)[1]-.4, .4, .499))
Z = np.linspace(1e-6, 1-1e-9, 400001); print('  max of R_0.35: sigma=%.6f C*=%.7f; largest value of R_0.35 on a 400001-point grid %.7f' % (*peak(.35), max(R(v, .35) for v in Z)))
s = zeros(mk(.35))[1]; print('  tau=0.35: starts to (1,1), to the trap:', grid(mk(.35), s))
z0 = zeros(mk(0))[0]; n = 0
for i in range(20):
    for j in range(20):
        q = solve_ivp(lambda t, y: mk(0).F(y), (0, 1e6), [lg((i+.5)/20), lg((j+.5)/20)], method='LSODA', rtol=1e-9, atol=1e-11)
        n += np.abs(ex(q.y[:, -1])-z0).max() < 1e-4
print('  tau=0: starts within 1e-4 of the trap %.5f at t=1e6: %d of 400' % (z0, n))
for C in (.5048845-1e-3,):
    s = zeros(mk(.35, C))[1]; print('  C=C*-1e-3: starts to (1,1), to the trap:', grid(mk(.35, C), s))

print('== Example (cooperativity fails): gamma=.005, rho=1/4, eta=1, tau=1/2, C=.4659')
M = Model('power', .005, .25, 1., .5, C=.4659); z = zeros(M, 40000); print('  zeros of D:', z); s = z[1]
v = np.unique(np.r_[np.linspace(1e-3, 1, 1500), s, 1.]); X = np.array([[M.X(a, b) for b in v] for a in v])
A, B = np.meshgrid(v, v, indexing='ij'); on = (np.maximum(A, B) >= s) & (np.minimum(A, B) <= s)
Xc = np.where(on, X, np.inf)/.005; i, j = np.unravel_index(Xc.argmin(), Xc.shape)
print('  smallest X/gamma on the cross, edges included: %.4f at (%.5f, %.5f)' % (Xc.min(), v[i], v[j]))

print('== Prelec example: smallest X found on W')
M2 = Model('prelec', 0.7250529723487589, 0.5308016809603548, 0.2593340392557618, 0.12060915622830215, G=2.7669971264937487, L=1., lam=2.25)
s = brentq(M2.D, .7, .95); eps, l, vv = .03, s-.005, s+.005
best = (np.inf,)
g1 = np.r_[np.linspace(eps, vv, 900), eps+1e-6*np.arange(1, 10)]; g2 = np.r_[np.linspace(l, 1, 900), l+1e-6*np.arange(1, 10)]
for a in g1:
    for b in g2:
        if eps < min(a, b) < vv and max(a, b) > l:
            for x, y in ((a, b), (b, a)):
                t = M2.X(x, y)
                if t < best[0]: best = (t, x, y)
print('  saddle %.6f; smallest X %.5f at (%.5f, %.5f)' % (s, *best))

print('== sharing without C>0: X can be negative at tau=0')
M3 = Model('power', .5, .8, .5, 0., C=-.5); print('  C=-0.5, gamma=.5, rho=.8, eta=.5: X/gamma at (.01,.01) = %.1f' % (M3.X(.01, .01)/.5))
