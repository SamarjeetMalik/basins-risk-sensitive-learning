"""Checks for Proposition (sym-Ls) and Lemma (antisym) of basins_open.

1. g and X in model.py agree with finite differences of J (power and Prelec, 40 digits).
2. g agrees with the paper's closed form (multisaddle_check.grad1 / cross) under power weighting.
3. Lemma twosided:  sign( x g(x,y) - D(sqrt(xy)) ) = sign(y - x), for random (x,y),
   including C <= 0 (power) and Prelec with either sign of G-1-lam*L.
4. Newton search for interior stationary points with p1 != p2, power weighting, C <= 0,
   tau < 1/2, eta > 0: the case the paper lists as open. Expected: none.
5. At diagonal points:  z^2 (beta - alpha) - z g(z,z) = -dF/ds > 0, so beta - alpha > 0 at every
   diagonal stationary point (antisymmetric eigenvalue negative), for any C.
Usage: nice -n 10 python symmetry_check.py
"""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from model import Model
from scipy.optimize import root

random.seed(20261129)
mp.mp.dps = 40

def rand_power(Crange):
    return Model('power', random.uniform(0.05, 1.0), random.uniform(0.05, 0.95),
                 random.uniform(0.05, 1.0), random.choice([0, 0.1, 0.25, 0.4, 0.5, random.uniform(0, .5)]),
                 C=random.uniform(*Crange))

def rand_prelec(sgn):
    lam, L = 2.25, 1.0
    a = random.uniform(0.3, 0.98)
    G = 1 + lam*L*(1 + sgn*random.uniform(0.05, 2))
    return Model('prelec', a, random.uniform(0.05, 0.95), random.uniform(0.05, 1.0),
                 random.uniform(0, .5), G=G, L=L, lam=lam)

def to_mp(M):
    f = lambda v: None if v is None else mp.mpf(v)
    par = mp.mpf(M.par)
    return Model(M.fam, par, f(M.rho), f(M.eta), f(M.tau), C=f(M.C), G=f(M.G), L=f(M.L), lam=f(M.lam), m=mp)

# ---------------------------------------------------------------- 1. derivatives
print("== 1. g = dJ/dx and X = dg/dy against 40-digit finite differences")
worst = 0
for k in range(60):
    M = to_mp(rand_power((-3, 3)) if k % 2 else rand_prelec(random.choice([-1, 1])))
    x, y = mp.mpf(random.uniform(.02, .98)), mp.mpf(random.uniform(.02, .98))
    h = mp.mpf(10)**-12
    gfd = (M.J(x+h, y) - M.J(x-h, y))/(2*h)
    Xfd = (M.g(x, y+h) - M.g(x, y-h))/(2*h)
    e1 = abs(gfd - M.g(x, y))/(1+abs(gfd)); e2 = abs(Xfd - M.X(x, y))/(1+abs(Xfd))
    worst = max(worst, e1, e2)
print("   worst relative error over 60 random (model, point) pairs: %.2e" % worst)

# ---------------------------------------------------------------- 2. paper's formula
print("== 2. agreement with multisaddle_check.grad1 / cross (power weighting)")
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import multisaddle_check as P
worst = 0
for k in range(2000):
    M = rand_power((-3, 3))
    x, y = random.uniform(.01, .99), random.uniform(.01, .99)
    a = P.grad1(x, y, M.C, M.rho, M.eta, M.par, M.tau); b = M.g(x, y)
    c = P.cross(x, y, M.C, M.rho, M.eta, M.par, M.tau); d = M.X(x, y)
    worst = max(worst, abs(a-b)/(1+abs(a)), abs(c-d)/(1+abs(c)))
print("   worst relative difference over 2000 points: %.2e" % worst)

# ---------------------------------------------------------------- 3. two-sided lemma
print("== 3. two-sided comparison: sign(x g(x,y) - D(sqrt(xy))) == sign(y-x)")
for label, gen in [('power, C in [-3,0]', lambda: rand_power((-3, 0))),
                   ('power, C in [0,3]', lambda: rand_power((0, 3))),
                   ('prelec, G-1 < lam L', lambda: rand_prelec(-1)),
                   ('prelec, G-1 > lam L', lambda: rand_prelec(1))]:
    bad = 0; n = 0; minmargin = float('inf')
    for k in range(300):
        M = gen()
        for j in range(40):
            x = math.exp(random.uniform(math.log(1e-4), math.log(.9999)))
            y = math.exp(random.uniform(math.log(1e-4), math.log(.9999)))
            if abs(x-y) < 1e-9: continue
            z = math.sqrt(x*y)
            v = x*M.g(x, y) - M.D(z); n += 1
            if v*(y-x) <= 0: bad += 1
            minmargin = min(minmargin, v/(y-x))
    print("   %-22s points %6d  violations %d  min of (xg-D)/(y-x): %.3e" % (label, n, bad, minmargin))

# ---------------------------------------------------------------- 4. asymmetric equilibria, C <= 0
print("== 4. Newton search for asymmetric interior stationary points, power weighting, C <= 0")
found = 0; sets = 0; conv = 0
for k in range(1500):
    M = Model('power', random.uniform(0.05, 1.0), random.uniform(0.02, 0.98), random.uniform(0.02, 1.0),
              random.choice([0, 0.1, 0.25, 0.4, random.uniform(0, .49)]), C=-random.uniform(0, 4))
    sets += 1
    for j in range(12):
        th0 = [random.uniform(-8, 8), random.uniform(-8, 8)]
        def fun(th):
            p1 = 1/(1+math.exp(-th[0])); p2 = 1/(1+math.exp(-th[1]))
            return [M.g(p1, p2), M.g(p2, p1)]
        try:
            sol = root(fun, th0, method='hybr', tol=1e-14)
        except (OverflowError, ValueError, ZeroDivisionError):
            continue
        if not sol.success: continue
        p1 = 1/(1+math.exp(-sol.x[0])); p2 = 1/(1+math.exp(-sol.x[1]))
        res = max(abs(v) for v in fun(sol.x))
        if res < 1e-10 and 1e-6 < min(p1, p2) and max(p1, p2) < 1-1e-6:
            conv += 1
            if abs(p1-p2) > 1e-6:
                found += 1; print("   ASYMMETRIC:", M.par, M.rho, M.eta, M.tau, M.C, p1, p2, res)
print("   parameter sets %d, converged interior roots %d, asymmetric %d" % (sets, conv, found))

# ---------------------------------------------------------------- 5. antisymmetric eigenvalue
print("== 5. z^2(beta-alpha) - z g(z,z) > 0 on the diagonal (40 digits, alpha by difference)")
worst = float('inf')
for k in range(400):
    M0 = rand_power((-3, 3)) if k % 2 else rand_prelec(random.choice([-1, 1]))
    M = to_mp(M0)
    z = mp.mpf(math.exp(random.uniform(math.log(1e-3), math.log(.999))))
    h = mp.mpf(10)**-15
    alpha = (M.g(z+h, z) - M.g(z-h, z))/(2*h); beta = M.X(z, z)
    val = z*z*(beta - alpha) - z*M.g(z, z)
    # direct derivative of x g along (z e^-s, z e^s) at s=0
    s = mp.mpf(10)**-15
    dir_ = ((z*mp.e**(-s))*M.g(z*mp.e**(-s), z*mp.e**s) - (z*mp.e**s)*M.g(z*mp.e**s, z*mp.e**(-s)))/(2*s)
    assert abs(dir_ - val) < mp.mpf(10)**-8*(1+abs(val)), (dir_, val)
    worst = min(worst, float(val/(z*z)))
print("   min over 400 diagonal points of (beta-alpha) - g/z: %.3e  (must be > 0)" % worst)
