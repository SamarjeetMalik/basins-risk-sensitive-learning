"""Every interior equilibrium of the sharing example (Figure 7.1), without a root search (all are diagonal, by Proposition 3.2).  Numerical (50 digits), not an interval proof.

On the diagonal, g(z,z) is linear in tau: g = A(z) + tau*B(z), and B > 0 (Theorem 7.1 at x = y, eta > 0).  So z in (0,1) is an equilibrium
at sharing tau if and only if tau = T(z) = -A(z)/B(z).  Plotting z against T(z) therefore shows every interior equilibrium.
Differentiating g(z,z) = 0 along the curve gives D'(z) = -z B(z) T'(z).  By Lemma 3.3, the eigenvalue in the direction (1,-1) is always
negative, and the one in the direction (1,1) has the sign of D'.  So T' > 0 means stable, T' < 0 means a saddle, and a turning
point of T (a sign change of T') is a merger.  T' = 0 without a sign change would be a degenerate equilibrium; the scan shows none.
Parameters: gamma = 1/4, rho = 1/2, eta = 1, C = 0.4.   Run: python -I -B sharing_branches.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath
from mpmath import mp, mpf, findroot
from model import Model
mp.dps = 50
def mk(t, m=mpmath): return Model('power', mpf(1)/4, mpf(1)/2, mpf(1), mpf(t), C=mpf(2)/5, m=m)
M0, M5 = mk(0), mk(mpf(1)/2)
A = lambda z: M0.g(z, z)
B = lambda z: 2*(M5.g(z, z) - M0.g(z, z))
T = lambda z: -A(z)/B(z)
H = mpf(10)**-15
dT = lambda z: (T(z + H) - T(z - H))/(2*H)

def folds():
    """Turning points of T, located by bisection on T'.  The fixed brackets come from the grid scan, which runs only when
    this file is run directly.  The figure script does not run the scan, but it checks that T is monotone at the points it plots."""
    def bis(a, b):
        a, b = mpf(a), mpf(b); fa = dT(a); assert fa*dT(b) < 0
        while b - a > mpf(10)**-25:
            c = (a + b)/2
            if fa*dT(c) > 0: a = c
            else: b = c
        return (a + b)/2
    return [(z, T(z)) for z in (bis('.40', '.45'), bis('.97', '.98'))]

def jac_eigs(t, z):
    """Eigenvalues of the logit-field Jacobian at (z,z), by central differences; separate from the T' rule above."""
    M = mk(t); h = mpf(10)**-15; th = mpmath.log(z/(1 - z))
    def F(a, b):
        p, q = 1/(1 + mpmath.exp(-a)), 1/(1 + mpmath.exp(-b))
        return p*(1 - p)*M.g(p, q)
    d1 = (F(th + h, th) - F(th - h, th))/(2*h); d2 = (F(th, th + h) - F(th, th - h))/(2*h)
    return d1 + d2, d1 - d2                           # directions (1,1) and (1,-1)

if __name__ == '__main__':
    n = 20000; Z = [mpf(i)/n for i in range(1, n + 1)]
    b = [B(z) for z in Z]; print('min of B on z = i/%d, i = 1..%d: %s' % (n, n, mp.nstr(min(b), 8))); assert min(b) > 0
    t = [T(z) for z in Z]; s = [t[i+1] > t[i] for i in range(n - 1)]
    ch = [i for i in range(n - 2) if s[i] != s[i+1]]
    print('T changes direction near z =', [float(Z[i+1]) for i in ch], '(grid scan)'); assert len(ch) == 2
    f = folds()
    for z, v in f: print('fold: z = %s, tau = %s' % (mp.nstr(z, 10), mp.nstr(v, 10)))
    for k in (3, 6, 9, 12): print('  T(1 - 1e-%d) = %s' % (k, mp.nstr(T(1 - mpf(10)**-k), 15)))
    print('T(1) = %s; exact: g(1,1) = 0 gives tau = (eta - (1+C) rho)/eta = 3/10' % mp.nstr(T(mpf(1)), 15)); assert abs(T(mpf(1)) - mpf(3)/10) < mpf(10)**-40
    print("T'(1) = %s (one-sided; positive, so the upper stable branch meets z = 1 at tau = 3/10 without turning)" % mp.nstr((T(mpf(1)) - T(1 - H))/H, 8))
    print('T < 0 for grid z below %s, so tau = 0 has the single equilibrium z = %s' % (mp.nstr(min(z for z, v in zip(Z, t) if v > 0), 6), mp.nstr(findroot(T, (mpf('.1'), mpf('.12')), solver='anderson'), 8)))
    print('Equilibria at sample values (bisection on each monotone piece of T), with Jacobian eigenvalues in the directions (1,1) and (1,-1):')
    zf1, zf2 = f[0][0], f[1][0]; pieces = [(mpf('.05'), zf1, 1), (zf1, zf2, -1), (zf2, mpf(1), 1)]
    for tau in ('0', '.25', '.2994', '.2995', '.2998', '.3', '.301', '.32', '.36', '.40', '.44', '.4547', '.4548'):
        tv = mpf(tau); out = []
        for a, c, sg in pieces:
            fa, fc = T(a) - tv, T(c) - tv
            if fa*fc >= 0: continue
            lo, hi = a, c
            while hi - lo > mpf(10)**-30:
                m = (lo + hi)/2
                if (T(m) - tv)*fa > 0: lo = m
                else: hi = m
            e1, e2 = jac_eigs(tv, lo); kind = 'stable' if sg > 0 else 'saddle'
            assert e2 < 0 and (e1 < 0) == (sg > 0), 'the two stability tests disagree'
            out.append('%s %s (%s, %s)' % (mp.nstr(lo, 7), kind, mp.nstr(e1, 3), mp.nstr(e2, 3)))
        print('  tau = %-6s' % tau, '; '.join(out) or 'no interior equilibrium')
    print('the T\' rule and the Jacobian agree at every point listed')
