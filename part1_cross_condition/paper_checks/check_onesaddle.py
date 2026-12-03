"""Checks the formulas that step2_onesaddle.tex copies from the notes (Lemma 104 and Theorem 105), against this paper's definitions.  50 digits.  Numerical, not a proof.
Paper: D(z) = gamma rho^gamma z^(2 gamma) (C - R_tau(z)), D(z) = z g(z,z).  Checks:
 (1) f(p) = rho^gamma R_tau(s), p = (1-s)/s.
 (2) R_tau'(s) = s^(-2 gamma) rho^(-gamma) lambda^(-2 kappa) G for both choices of units in (GJ).
 (3) psi(r) = l^(2 kappa) q^(1+kappa) f'(l r).
 (4) the hand step of Lemma A (u >= 7): J > 0 at random allowed points.
 (5) random parameters with C > 0: at most one candidate when gamma <= 0.47 (grid only); and the five-point example at gamma = 0.54 (audit a18) has two.
Run: python -I -B check_onesaddle.py"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath
from mpmath import mp, mpf, diff
from model import Model
mp.dps = 50; rnd = random.Random(20261202); U = lambda a, b: mpf(rnd.uniform(a, b)); worst = {}; bad = []
def rec(name, err, tol):
    worst[name] = max(worst.get(name, mpf(0)), err)
    if not err <= tol: bad.append((name, mp.nstr(err, 5)))
def Rt(M, z): return M.C - M.g(z, z)/(M.par*M.rho**M.par*z**(2*M.par - 1))    # R = C - D/(gamma rho^gamma z^2gamma), with D = z g(z,z)
def f_notes(p, g, t, e, r):
    k = 1 - g
    return t*((e - r + (1 - e)*p)/(r + 2*e*p + p*p)**k + (p - r)/(r + p*p)**k) + (1 - 2*t)*(p + e - r)/(r + e*p + p*p)**k
def GJ(s, g, t, e, r, R, E, lam):
    k = 1 - g; P = 1 - 2*g; u = (1 - s)/lam
    A = R*s*s + 2*E*s*u + u*u; B = R*s*s + u*u; Q = R*s*s + E*s*u + u*u; V = u + (E - lam*R)*s; c2 = 1 + r - e
    J = 2*t*((E*E - R)*A**(-1 - k) - R*B**(-1 - k)) + (1 - 2*t)*Q**(-1 - k)*(V*V - R - c2*Q)
    return P*(t*((1 - e)*A**-k + B**-k) + (1 - 2*t)*Q**-k) + k*s*J, J
def psi(rr, g, t, e, l):
    k = 1 - g; P = 1 - 2*g; w = 1 + l*rr; a = 1 + 2*e*rr + rr*rr; b = 1 + rr*rr; q = 1 + e*rr + rr*rr
    na = 2*k*(e*e - 1)*w + P*(1 - e*l)*a; nb = 2*k*w - P*b; nq = k*(rr + e - l)*(e + 2*rr) - q
    return -t*((q/a)**(1 + k)*na - (q/b)**(1 + k)*nb) - (1 - 2*t)*nq
for i in range(300):
    g, t, eta, rho, s = U(.01, .49), U(0, .5), U(.05, 1), U(.01, .95), U(.05, .95)
    M = Model('power', g, rho, eta, t, C=mpf(1), m=mpmath); k = 1 - g; p = (1 - s)/s; R = Rt(M, s)
    rec('(1) f(p) = rho^g R_tau', abs(f_notes(p, g, t, eta, rho) - rho**g*R)/(1 + abs(R)), mpf(10)**-40)
    dR = diff(lambda z: Rt(M, z), s)
    for name, (RR, E, lam) in (('omega,1,eta', (rho/eta**2, 1, eta)), ('1,e,l', (1, eta/mp.sqrt(rho), mp.sqrt(rho)))):
        G, J = GJ(s, g, t, eta, rho, RR, E, lam); rec('(2) G in units ' + name, abs(s**(-2*g)*rho**-g*lam**(-2*k)*G - dR)/(1 + abs(dR)), mpf(10)**-30)
    l = mp.sqrt(rho); e = eta/l; rr = p/l
    fp = diff(lambda x: f_notes(x, g, t, eta, rho), p); q = 1 + e*rr + rr*rr
    rec('(3) psi = l^2k q^(1+k) f\'', abs(psi(rr, g, t, e, l) - l**(2*k)*q**(1 + k)*fp)/(1 + abs(fp)), mpf(10)**-30)
n = 0
for i in range(20000):
    g, t, eta = U(.0001, .5), U(0, .5), U(.0001, 1); om = U(0, 1)*mpf('0.1'); rho = om*eta*eta; u = U(7, 7 + 400*rnd.random()**3)
    s = 1 - eta*u
    if not 0 < s < 1 or rho <= 0: continue
    G, J = GJ(s, g, t, eta, rho, om, 1, eta); n += 1
    if not J > 0: bad.append(('(4) J > 0 for u >= 7', mp.nstr(J, 5)))
print('(4) J > 0 at %d random points with omega <= 0.1 and u >= 7' % n)
two = 0; tested = 0
for i in range(300):
    g, t, eta, rho = U(.02, .47), U(0, .5), U(.05, 1), U(.02, .95); M = Model('power', g, rho, eta, t, C=mpf(1), m=mpmath)
    zs = [mpf(j)/1500 for j in range(1, 1500)]; R = [float(Rt(M, z)) for z in zs]
    # a candidate for some C > 0 is a point with R > 0 and R' <= 0; count separate decreasing runs of R where R > 0
    runs, inrun = 0, False
    for j in range(len(R) - 1):
        dec = R[j+1] <= R[j] and R[j] > 0
        if dec and not inrun: runs += 1
        inrun = dec
    tested += 1; two += runs >= 2
print('(5) gamma <= 0.47: %d random settings, %d with two separate decreasing runs of R where R > 0 (grid of 1500 points)' % (tested, two))
M = Model('power', mpf('.54'), mpf('.17'), mpf(1), mpf('.5'), C=mpf('1.6424408'), m=mpmath); z = [mpf(j)/4000 for j in range(1, 4000)]; D = [M.D(v) for v in z]
zs = [z[j] for j in range(len(z) - 1) if D[j]*D[j+1] < 0]; kinds = ['saddle' if D[z.index(v)] < 0 else 'sink' for v in zs]
print('(5) gamma = 0.54 example (audit a18): zeros of D near', [mp.nstr(v, 4) for v in zs], kinds, '-> two candidates, so the theorem cannot hold for every gamma < 1')
for k_, v in worst.items(): print('  largest error %-32s %s' % (k_, mp.nstr(v, 3)))
print('PROBLEMS:', bad[:5] if bad else 'none'); sys.exit(1 if bad or two else 0)
