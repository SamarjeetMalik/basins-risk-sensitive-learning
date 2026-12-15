r"""code/ghost_interval.py -- interval-arithmetic (mpmath.iv, outward rounded) certificate of
Assumption 10.2 for the worked example gamma=1/4, rho=1/2, eta=1, tau=0.35,
m0=0.05, m1=0.95. The cover in (c) starts at 0.0499 < 0.05, so the binary rounding of 0.05 is covered.
Provenance: written and run by an AI audit (Claude Opus 5.5, 14 Dec 2026) as checks/P10a/ghost_interval.py;
this is the run cited in the paper (archived as checks/lead/ghost/ghost_interval_lead.py, m0 = 0.0499).
Re-run in AI audits only (EDIT2; REF1 with a separately written evaluator). NOT checked by the author.
Requires mpmath (tested 1.4.1) and sympy (tested 1.14.0). Run: python -I ghost_interval.py

Certificate structure:
 (a) R'' < 0 on W = [z0-d, z0+d]                        (subdivision)
 (b) R'(z0-d) > 0 > R'(z0+d)  => R has exactly one critical point zbar in W,
     it is the strict maximum of R on W, and b = -R''(zbar)/2 > 0 by (a).
 (c) sup R on [m0,1] \ (z0-d, z0+d) < inf R([z0,z0]) <= R(zbar)  (subdivision)
 Then R(zbar) > R(z) for all z in [m0,1]\{zbar}, b > 0, m0 < zbar < m1.
"""
import sympy as sp
from mpmath import iv, mp, mpf

iv.dps = 30; mp.dps = 30
z = sp.symbols('z', positive=True)
gam = sp.Rational(1, 4); rho = sp.Rational(1, 2); eta = sp.Integer(1); tau = sp.Rational(35, 100)
Q3 = rho*z**2 + (1-z)**2; Q2 = Q3 + eta*(1-z)*z; Q1 = Q2 + eta*z*(1-z)
d3 = (rho+1)*z - 1; d2 = (rho+1-eta)*z - 1; d1 = (rho+1-2*eta)*z + eta - 1
R = -(z**(1-2*gam)/rho**gam)*(tau*Q1**(gam-1)*d1 + (1-2*tau)*Q2**(gam-1)*d2 + tau*Q3**(gam-1)*d3)
R1 = sp.diff(R, z); R2 = sp.diff(R, z, 2)
# sanity: compare with the derivative-free (eq:Rtau) form through x-derivatives
x, y = sp.symbols('x y', positive=True)
q3 = rho*x*y + (1-x)*(1-y); q2 = q3 + eta*(1-x)*y; q1 = q2 + eta*x*(1-y)
Rgen = (-(x**(1-2*gam)/rho**gam)*sum(a*q**(gam-1)*sp.diff(q, x) for a, q in [(tau, q1), (1-2*tau, q2), (tau, q3)])).subs(y, x).subs(x, z)
assert sp.simplify(Rgen - R) == 0

def ive(e, Z):
    """evaluate sympy expression e at interval Z with outward-rounded interval arithmetic"""
    if e == z:
        return Z
    if e.is_Rational:
        return iv.mpf(int(e.p))/iv.mpf(int(e.q))
    if e.is_Add:
        out = iv.mpf(0)
        for a in e.args: out = out + ive(a, Z)
        return out
    if e.is_Mul:
        out = iv.mpf(1)
        for a in e.args: out = out * ive(a, Z)
        return out
    if e.is_Pow:
        base, ex = e.args
        B = ive(base, Z)
        if ex.is_Integer:
            return B**int(ex)
        assert ex.is_Rational and B.a > 0, (e, B)
        return iv.exp(ive(ex, Z)*iv.log(B))
    raise ValueError(e)
def ivfun(expr):
    return lambda Z: ive(expr, Z)
fR, fR1, fR2 = ivfun(R), ivfun(R1), ivfun(R2)

def I(a, b):
    return iv.mpf([a, b])

# test that powers are evaluated in interval arithmetic
t = fR(I('0.4', '0.5')); assert isinstance(t, type(iv.mpf(1))), type(t)

z0 = mpf('0.47975930093644211274'); d = mpf('0.002')
m0, m1 = mpf('0.0499'), mpf('0.95')  # lead: start below 0.05 so binary rounding of 0.05 is covered
assert m0 < z0 - d and z0 + d < m1

def certify_neg(f, a, b, depth=0, maxdepth=40, stats=None):
    """prove f < 0 on [a,b] by bisection"""
    v = f(I(a, b))
    if v.b < 0:
        stats[0] += 1; return True
    if depth >= maxdepth:
        return False
    mid = (a+b)/2
    return certify_neg(f, a, mid, depth+1, maxdepth, stats) and certify_neg(f, mid, b, depth+1, maxdepth, stats)

# (a)
st = [0]
okA = certify_neg(fR2, z0-d, z0+d, stats=st)
print('(a) R\'\' < 0 on W:', okA, ' boxes:', st[0])
# (b)
l = fR1(I(z0-d, z0-d)); rgt = fR1(I(z0+d, z0+d))
okB = l.a > 0 and rgt.b < 0
print('(b) R\'(z0-d) in', l, ' R\'(z0+d) in', rgt, ' ok:', okB)
# (c)
Lb = fR(I(z0, z0)).a
print('    inf R(z0) =', Lb)
g = lambda Z: fR(Z) - Lb
st = [0]
okC1 = certify_neg(g, m0, z0-d, stats=st, maxdepth=50)
n1 = st[0]; st = [0]
okC2 = certify_neg(g, z0+d, mpf(1), stats=st, maxdepth=50)
print('(c) R < R(z0) on [m0, z0-d]:', okC1, n1, 'boxes;  on [z0+d, 1]:', okC2, st[0], 'boxes')
print('CERTIFIED' if (okA and okB and okC1 and okC2) else 'NOT CERTIFIED')
# report enclosure of b at zbar in W
bW = -fR2(I(z0-d, z0+d))/2
print('b in', bW, ' (enclosure over W)')
