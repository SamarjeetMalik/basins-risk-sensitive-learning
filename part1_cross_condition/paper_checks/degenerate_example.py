"""Degenerate diagonal zero (saddle-node) in the worked example, and what happens nearby in C.

Worked example: power weighting gamma=1/4, rho=1/2, eta=1, tau=0.35 (cooperative: tau eta^2 <= rho).
At C = C* = local max of R_tau between the trap and the saddle, these two merge into one
zero sigma of D with D >= 0 everywhere (pattern '++'). Theorem A predicts:
  basin(sigma) = {y <= H(x)},  basin(1,1) = {y > H(x)},
with H the curve of points converging to sigma along the strong stable direction (1,-1).
Stop rules used in the simulation (both proved):
  max(p) < sigma  ->  sigma   (sandwich between two diagonal points that converge to sigma)
  min(p) > sigma  ->  (1,1)   (Theorem basins (a), D > 0 on (sigma,1))
We also run C = C* -/+ 1e-3 to show how the basins behave under perturbation of C.
Usage: nice -n 10 python degenerate_example.py
"""
import math, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, diag_zeros
from scipy.optimize import minimize_scalar
from scipy.integrate import solve_ivp

gam, rho, eta, tau = 0.25, 0.5, 1.0, 0.35
base = Model('power', gam, rho, eta, tau, C=0.0)
def R(z):   # R_tau(z) = -Vx(z,z) / (gam rho^gam z^(2gam-1))
    return -base.Vx(z, z)/(gam*rho**gam*z**(2*gam-1))

res = minimize_scalar(lambda z: -R(z), bounds=(0.25, 0.7), method='bounded', options={'xatol': 1e-13})
sigma, Cstar = res.x, R(res.x)
grid = [i/20000 for i in range(1, 20000)]
others = max(R(z) for z in grid if abs(z-sigma) > 1e-2)
print("sigma = %.10f   C* = R_tau(sigma) = %.12f   max R_tau away from sigma = %.6f   R_tau(1) = %.6f"
      % (sigma, Cstar, others, (eta*(1-tau)-rho)/rho))

def analyse(C, label, n=20, horizon=1e8):
    M = Model('power', gam, rho, eta, tau, C=C)
    zs, pos0, pos1 = diag_zeros(M)
    print("\n== %s: C = %.12f" % (label, C))
    print("   sign-changing zeros of D:", [(round(z, 6), p) for z, p in zs], " D>0 near 0:", pos0, " near 1:", pos1)
    print("   min D on grid: %.3e   min X on 200x200 grid: %.4f" %
          (min(M.D(z) for z in grid), min(M.X((i+.5)/200, (j+.5)/200) for i in range(200) for j in range(200))))
    return M, zs

def jac_diag(M, z, h=1e-7):
    a = (M.g(z+h, z) - M.g(z-h, z))/(2*h); b = M.X(z, z); return a, b

def trace(M, s, eps=1e-7, dt=0.05):
    """backward trace of the branch with x<s<y, fixed-step RK4 in logit coordinates"""
    L = lambda p: math.log(p/(1-p))
    th = [L(s-eps), L(s+eps)]; pts = [(s, s)]
    f = lambda th: [-v for v in M.F(th)]
    for k in range(4000000):
        k1 = f(th); k2 = f([th[i]+dt/2*k1[i] for i in range(2)]); k3 = f([th[i]+dt/2*k2[i] for i in range(2)])
        k4 = f([th[i]+dt*k3[i] for i in range(2)])
        th = [th[i]+dt/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(2)]
        p = [1/(1+math.exp(-t)) for t in th]
        if k % 50 == 0: pts.append(tuple(p))
        if p[0] < 1e-7 or p[1] > 1-1e-7: break
    pts.append(tuple(p))
    return sorted(pts + [(b, a) for a, b in pts]), pts[-1]

def height(curve, x):
    lo, hi = 0, len(curve)-1
    if x <= curve[0][0]: return curve[0][1]
    if x >= curve[-1][0]: return curve[-1][1]
    while hi-lo > 1:
        mid = (lo+hi)//2
        if curve[mid][0] < x: lo = mid
        else: hi = mid
    (x0, y0), (x1, y1) = curve[lo], curve[hi]
    return y0+(y1-y0)*(x-x0)/(x1-x0) if x1 > x0 else y0

def simulate(M, rules, start, horizon):
    # each rule (name, fn): the start is classified `name` once fn(p) < 0
    L = lambda p: math.log(p/(1-p))
    for name, fn in rules:
        if fn(list(start)) < 0: return name, 0.0
    evs = []
    for name, fn in rules:
        ev = (lambda fn: (lambda t, th: fn([1/(1+math.exp(-q)) for q in th])))(fn)
        ev.terminal = True; ev.direction = -1; evs.append(ev)
    sol = solve_ivp(lambda t, th: M.F(th), (0, horizon), [L(start[0]), L(start[1])], method='LSODA',
                    rtol=1e-10, atol=1e-12, events=evs)
    for i, (name, fn) in enumerate(rules):
        if len(sol.t_events[i]): return name, sol.t_events[i][0]
    return None, sol.t[-1]

# ---------------------------------------------------------------- exactly degenerate
M, zs = analyse(Cstar, "degenerate C = C*")
h = 1e-4
Dp = (M.D(sigma+h)-M.D(sigma-h))/(2*h); Dpp = (M.D(sigma+h)-2*M.D(sigma)+M.D(sigma-h))/h**2
a, b = jac_diag(M, sigma)
print("   at sigma: D = %.3e  D' = %.3e  D'' = %.4f   alpha+beta = %.3e   alpha-beta = %.4f   X = %.4f"
      % (M.D(sigma), Dp, Dpp, a+b, a-b, b))
curve, end = trace(M, sigma)
print("   strong-stable curve traced backward ends at (%.3e, %.10f)" % end)
mono = all(curve[i+1][1] <= curve[i][1] + 1e-12 for i in range(len(curve)-1))
print("   traced curve is non-increasing:", mono, "  H(0.1)=%.4f H(0.3)=%.4f H(0.5)=%.4f" %
      (height(curve, .1), height(curve, .3), height(curve, .5)))
n = 20
rules = [('sigma', lambda p: max(p) - sigma + 1e-9), ('AA', lambda p: sigma + 1e-9 - min(p))]
agree = dis = unres = 0; cnt = {'sigma': 0, 'AA': 0}; tmax = 0
for i in range(n):
    for j in range(n):
        p0 = ((i+.5)/n, (j+.5)/n)
        pred = 'AA' if p0[1] > height(curve, p0[0]) else 'sigma'
        out, t = simulate(M, rules, p0, 1e9)
        if out is None: unres += 1; print("   unresolved", p0, "pred", pred); continue
        tmax = max(tmax, t); cnt[out] += 1
        if out == pred: agree += 1
        else: dis += 1; print("   DISAGREE", p0, "pred", pred, "got", out, "gap", p0[1]-height(curve, p0[0]))
print("   grid %dx%d: to sigma %d, to (1,1) %d; agree %d, disagree %d, unresolved %d; max stop time %.3g"
      % (n, n, cnt['sigma'], cnt['AA'], agree, dis, unres, tmax))
# near-curve starts
agree = dis = 0
for x in [0.05, 0.15, 0.3, 0.45, 0.6, 0.8, 0.95]:
    hx = height(curve, x)
    for d in [-0.01, 0.01, -0.003, 0.003]:
        y = hx + d
        if not (0 < y < 1): continue
        pred = 'AA' if d > 0 else 'sigma'
        out, t = simulate(M, rules, (x, y), 1e10)
        if out == pred: agree += 1
        else: dis += 1; print("   near-curve DISAGREE", (x, y), pred, out, t)
print("   starts at H(x) +/- {0.003, 0.01}: agree %d, disagree %d" % (agree, dis))
grid_sigma = cnt['sigma']

# ---------------------------------------------------------------- perturbations in C
for dC, label in [(-1e-3, "C = C* - 1e-3 (sink and saddle)"), (+1e-3, "C = C* + 1e-3 (no interior zero)")]:
    M2, zs2 = analyse(Cstar+dC, label)
    sad = [z for z, p in zs2 if p == '-+']
    if sad:
        c2, e2 = trace(M2, sad[0])
        below = sum(1 for i in range(n) for j in range(n) if (j+.5)/n < height(c2, (i+.5)/n))
        print("   saddle %.6f: curve ends at (%.2e, %.8f); grid starts below the saddle's curve: %d (vs %d to sigma at C*)"
              % (sad[0], e2[0], e2[1], below, grid_sigma))
        dev = max(abs(height(c2, x/200) - height(curve, x/200)) for x in range(1, 200))
        print("   max vertical distance between this curve and the C* strong-stable curve: %.4f" % dev)
    else:
        print("   no saddle: Theorem convergence / basins(a) gives every start -> (1,1); grid starts below old curve: %d -> 0"
              % grid_sigma)
