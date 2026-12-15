"""[Rounding fix of 14 Dec 2026: C3b upper x-edge now outward-rounded; exact coverage self-check added.]
Certificate for open problem 3 (-tau < C < 0): Assumption 4.1 for
gamma=1/2, rho=3/5, eta=3/10, tau=3/10, C=-1/10   (so C+tau=1/5>0, g11>0, edge incentive h>0 on (0,1)).

u = 1-y.  phi(u) = min(u^2/2, x0), x0 = 1/20.   S = {x <= phi(1-y)},  sigma(S) its mirror image.
L = S U sigma(S) U (0,ell]^2, ell = 1/5;  U = empty.
Pieces (A = analytic, I = interval; all with mpmath.iv, sqrt only, no fractional **):
 C1 (A, checked at one point by intervals): X > 0 on the cusp {0<x<=x1, u<sqrt(2x)}, x1=1/100, and on its mirror.
    Uses X >= C g^2 rho^g (xy)^(g-1) + g tau (1-g) rho Q3^(g-2) (other terms >= 0 since rho>=eta^2, 1+rho>=2 eta),
    Q3 <= rho x + u, xy >= x(1-u). The ratio of the two sides is decreasing in x, so checking x=x1 suffices.
 C2 (A, one point): g < 0 on S with u <= ua=1/20 (there x <= u^2/2). Bound:
    g/gam <= -|C| rho^g x^(g-1) (1-u)^g + tau rho ((1-x0)u)^(g-1) + (1-tau)(rho-eta)(eta(1-x0)(1-u))^(g-1);
    (LHS - first RHS term) is decreasing in u and the last term increasing, so checking u=ua suffices.
 C3 (I + A): g < 0 on S with ua <= u <= 3/8 (y >= 5/8): intervals for xt <= x <= phi(u), analytic bound for x < xt.
 C4 (A): g < 0 whenever the partner's probability is < 5/8 = 1/(1+rho) (all d_own Q_k < 0, risky < 0).
    This covers S with u > 3/8, the partner-small half for sigma(S) and S, and D<0 on (0,5/8).
 C5 (I): X > 0 on [x1,1]x[ell,1] U [ell,1]x[x1,1]  (W minus the cusps is inside this set).
"""
from mpmath import iv, mpf, mp
import time
iv.prec = 80
F = iv.mpf
gam, rho, eta, tau, C = F(1)/2, F(3)/5, F(3)/10, F(3)/10, -F(1)/10
x0, x1, ell, ua, xt = F(1)/20, F(1)/100, F(1)/5, F(1)/20, F(10)**-6
a = (tau, 1-2*tau, tau); vr = (rho-eta**2, rho, rho); cc = (1+rho-2*eta, 1+rho-eta, 1+rho)
sq = iv.sqrt

def Qs(x, y):
    Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
    d3 = (1+rho)*y - 1; d2 = (1+rho-eta)*y - 1; d1 = (1+rho-2*eta)*y - (1-eta)
    return (Q1, Q2, Q3), (d1, d2, d3)
def g(x, y):
    (Q1, Q2, Q3), (d1, d2, d3) = Qs(x, y)
    return gam*(a[0]*d1/sq(Q1) + a[1]*d2/sq(Q2) + a[2]*d3/sq(Q3)) + C*gam*sq(rho)*sq(y)/sq(x)
def X(x, y):
    Q = Qs(x, y)[0]; s = C*gam**2*sq(rho)/sq(x*y)
    for k in range(3):
        r = 1/sq(Q[k]); s = s + gam*a[k]*r*r*r*((1-gam)*vr[k] + gam*cc[k]*Q[k])
    return s
def phi(u): return min(u*u/2, mpf(1)/20)
def phi_up(u):
    # Rounding fix (14 Dec 2026): an upper bound for the exact min(u^2/2, 1/20), with outward rounding.
    # phi(u) above rounds to nearest at 53 bits and fell below the exact value in 21 of the 64 strips,
    # leaving slivers of width < 1e-19 uncovered.
    # Endpoints are read exactly (80-bit) from the interval results.
    U = F(u); hi = lambda I: mp.make_mpf(I._mpi_[1])
    return min(hi(U*U/2), hi(F(1)/20))

def certify(f, box, sign, maxdepth=34):
    stack, n = [(box, 0)], 0
    while stack:
        b, d = stack.pop(); n += 1
        v = f(iv.mpf([b[0][0], b[0][1]]), iv.mpf([b[1][0], b[1][1]]))
        if (sign > 0 and v.a > 0) or (sign < 0 and v.b < 0): continue
        if d >= maxdepth: return False, n, b
        (xl, xu), (yl, yu) = b
        if (xu-xl)/max(abs(xu), mpf(1e-30)) >= (yu-yl)/max(abs(yu), mpf(1e-30)):
            m = (xl+xu)/2; stack += [(((xl, m), (yl, yu)), d+1), (((m, xu), (yl, yu)), d+1)]
        else:
            m = (yl+yu)/2; stack += [(((xl, xu), (yl, m)), d+1), (((xl, xu), (m, yu)), d+1)]
    return True, n, None

res = {}; t0 = time.time()
assert (rho - eta**2).a > 0 and (1+rho-2*eta).a >= 0
# C1: ratio at x = x1, u = sqrt(2 x1)
lhs = tau*(1-gam)*rho*(1/sq(rho*x1 + sq(2*x1)))**3
rhs = -C*gam*sq(rho)/sq(x1*(1-sq(2*x1)))
res["C1 cusp X>0"] = (lhs.a > rhs.b, 1, (float(lhs.a), float(rhs.b)))
# C2: at u = ua
L2 = -C*sq(rho)*sq(1-ua)/sq(ua*ua/2)
R2a = tau*rho/sq((1-x0)*ua); R2b = (1-tau)*(rho-eta)/sq(eta*(1-x0)*(1-ua))
res["C2 corner g<0"] = ((L2 - R2a).a > 0 and (L2 - R2a - R2b).a > 0, 1, (float(L2.a), float((R2a+R2b).b)))
# C3a: analytic for x < xt, ua<=u<=3/8:   -|C| rho^g xt^(g-1) (5/8)^g + tau rho ((1-x0)ua)^(g-1) + (1-tau)(rho-eta)(eta(1-x0)5/8)^(g-1) < 0
v = C*sq(rho)*sq(F(5)/8)/sq(xt) + tau*rho/sq((1-x0)*ua) + (1-tau)*(rho-eta)/sq(eta*(1-x0)*F(5)/8)
res["C3a tiny x"] = (v.b < 0, 1, float(v.b))
# C3b: intervals.  Variables (x, u): boxes u in [ua, 3/8], x in [xt, phi(u_hi of box)]  (superset of S there)
def g_xu(xb, ub): return g(xb, 1-ub)
us = [mpf("0.0499") + (mpf(3)/8 - mpf("0.0499"))*i/64 for i in range(65)]   # starts below 1/20: no binary sliver
ok3, n3 = True, 0
for i in range(64):
    ul, uh = us[i], us[i+1]
    r = certify(g_xu, ((mpf(10)**-6, phi_up(uh)), (ul, uh)), -1)
    n3 += r[1]
    if not r[0]: ok3 = False; print("C3b FAIL", r); break
res["C3b S strip g<0"] = (ok3, n3, None)
# Coverage self-check in exact rationals (14 Dec 2026): the strips tile [ua', 3/8] with ua' < 1/20, each strip's
# x-range reaches at least the exact min(uh^2/2, 1/20), and C3b starts at or below the x where C3a stops.
from fractions import Fraction as Fr
def fr(x):
    m, e = int(x.man), int(x.exp)
    return Fr(m*2**e) if e >= 0 else Fr(m, 2**-e)
cov = fr(us[0]) < Fr(1, 20) and fr(us[-1]) >= Fr(3, 8)
cov = cov and all(fr(phi_up(us[i+1])) >= min(fr(us[i+1])**2/2, Fr(1, 20)) for i in range(64))
cov = cov and fr(mpf(10)**-6) <= fr(mp.make_mpf(xt._mpi_[0]))
res["C3 coverage (exact)"] = (cov, 0, None)
# C5: X>0 away from cusps and square
res["C5a X>0"] = certify(X, ((mpf("0.0099"), mpf(1)), (mpf("0.1999"), mpf(1))), +1)   # start below 1/100 and 1/5: no binary sliver
res["C5b X>0"] = certify(X, ((mpf("0.1999"), mpf(1)), (mpf("0.0099"), mpf(1))), +1)
# controls (must fail)
res["ctrl X>0 inside S"] = certify(X, ((mpf("1e-5"), mpf("1e-3")), (mpf("0.3"), mpf("0.9"))), +1, maxdepth=16)
res["ctrl g<0 in cusp"] = certify(g, ((mpf("1e-3"), mpf("2e-3")), (mpf("0.9999"), mpf("0.99995"))), -1, maxdepth=16)
for k, v in res.items(): print(f"{k:22s} ok={v[0]}  boxes={v[1]}  info={v[2]}")
good = all(res[k][0] for k in res if not k.startswith("ctrl")) and not any(res[k][0] for k in res if k.startswith("ctrl"))
print("total boxes", sum(v[1] for k, v in res.items() if not k.startswith("ctrl")), "time %.0fs" % (time.time()-t0))
print("CERTIFIED" if good else "NOT CERTIFIED")
