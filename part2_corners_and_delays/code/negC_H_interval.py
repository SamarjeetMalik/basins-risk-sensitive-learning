"""(gamma=1/2 hard-coded: fractional powers are written with iv.sqrt, which is correctly rounded;
 mpmath.iv ** with a fractional exponent can fail to enclose, audit A1, 3 Dec 2026.)
Interval certificate (mpmath.iv, outward rounding) of Assumption 4.1 (H) for the C<-tau example
gamma=1/2, rho=3/5, eta=3/10, tau=1/10, C=-1/5   (Remark 9.5 of the manuscript).

Drained lower set  L = {min(p1,p2) <= eps} U (0,ell]^2,  eps=1/50, ell=7/20;  U = empty.
Claims certified here (the analytic parts are in the docstrings of each step):
 P1  g(x,y) < 0 for x in (0,eps], y in [5/8,1]  (for y<5/8 analytic: every term negative)   [first half of (S), Lemma 8.1]
 P2  g(z,z) < 0 for z in [eps, 2/5]  (redundant: z<5/8 already gives g(z,z)<0 analytically; kept as a check)                [with P1: D<0 on (0,2/5], so (0,ell]^2 drains (Prop 3.4(b)), and zeta>eps]
 P3  X(x,y) > 0 on {min>=eps, max>=ell} (closure of W)
The second half of (S), g(y,x)<0 for partner x<=eps and every own y, is analytic: with partner x<1/(1+rho)
every d_own Q_k < 0 (proof of Thm 9.4(a), case 1, roles swapped), and the risky term is negative since C<0.
"""
from mpmath import iv, mpf
import sys, time
iv.prec = 80
F = iv.mpf
gam, rho, eta, tau, C = F(1)/2, F(3)/5, F(3)/10, F(1)/10, -F(1)/5
eps, ell = F(1)/50, F(7)/20
a = (tau, 1-2*tau, tau)
vr = (rho-eta**2, rho, rho)
cc = (1+rho-2*eta, 1+rho-eta, 1+rho)

def Qs(x, y):
    Q3 = rho*x*y + (1-x)*(1-y)
    Q2 = Q3 + eta*(1-x)*y
    Q1 = Q2 + eta*x*(1-y)
    d3 = (1+rho)*y - 1
    d2 = (1+rho-eta)*y - 1
    d1 = (1+rho-2*eta)*y - (1-eta)
    return (Q1, Q2, Q3), (d1, d2, d3)

def g(x, y):  # own x, partner y;  w=q^gamma, r(s)=C rho^gamma s^gamma
    (Q1, Q2, Q3), (d1, d2, d3) = Qs(x, y)
    V = gam*(a[0]*d1/iv.sqrt(Q1) + a[1]*d2/iv.sqrt(Q2) + a[2]*d3/iv.sqrt(Q3))
    return V + C*gam*iv.sqrt(rho)*iv.sqrt(y)/iv.sqrt(x)

def T12(x, y):  # k=1,2 terms of g
    (Q1, Q2, Q3), (d1, d2, d3) = Qs(x, y)
    return gam*(a[0]*d1/iv.sqrt(Q1) + a[1]*d2/iv.sqrt(Q2))

def X(x, y):  # eq. (X) of the paper
    Q = Qs(x, y)[0]
    s = C*gam**2*iv.sqrt(rho)/iv.sqrt(x*y)
    for k in range(3):
        r = 1/iv.sqrt(Q[k])
        s = s + gam*a[k]*(r*r*r)*((1-gam)*vr[k] + gam*cc[k]*Q[k])
    return s

def certify(f, box, sign, maxdepth=30):
    """Bisect box=[(xl,xu),(yl,yu)] (yl==yu=None for 1-D) until sign(f) certain on every piece."""
    stack, n = [(box, 0)], 0
    while stack:
        b, d = stack.pop(); n += 1
        if b[1] is None:
            v = f(iv.mpf([b[0][0], b[0][1]]))
        else:
            v = f(iv.mpf([b[0][0], b[0][1]]), iv.mpf([b[1][0], b[1][1]]))
        if (sign > 0 and v.a > 0) or (sign < 0 and v.b < 0):
            continue
        if d >= maxdepth:
            return False, n, b
        (xl, xu), yb = b
        if yb is None or (xu - xl) >= (yb[1] - yb[0]):
            xm = (xl + xu)/2
            stack += [(((xl, xm), yb), d+1), (((xm, xu), yb), d+1)]
        else:
            ym = (yb[0] + yb[1])/2
            stack += [(((xl, xu), (yb[0], ym)), d+1), (((xl, xu), (ym, yb[1])), d+1)]
    return True, n, None

M = lambda v: mpf(v)
res = {}
t0 = time.time()
# ---- P1, part (a): x in (0, xa], y >= 1/(1+rho).  Analytic bound:
#  (k=3 term) + (risky) <= (C+tau) gam rho^gam (1+rho)^(-gam) x^(gam-1) <= same at x=xa   (C+tau<0),
#  so g <= B(xa) + sup T12 over [0,xa]x[1/(1+rho),1].  Certify sup T12 + B(xa) < 0 by intervals.
xa = mpf("0.001"); ylo = 1/(1+M(3)/5)
B = (C+tau)*gam*iv.sqrt(rho)/iv.sqrt(1+rho)/iv.sqrt(F(xa))
res["P1a"] = certify(lambda x, y: T12(x, y) + B, ((M(0), xa), (ylo, M(1))), -1)
# P1, part (b): x in [xa, eps], y in [1/(1+rho), 1]: full g by intervals.
res["P1b"] = certify(g, ((xa, M(1)/50), (ylo, M(1))), -1)
# P1, part (c): y < 1/(1+rho): every term negative (analytic; see proof of Thm 9.4(a), case 1). Spot-check only:
res["P1c_spot"] = (g(F("0.01"), F("0.5")).b < 0, 0, None)
# ---- P2: g(z,z) < 0 on [eps, 2/5]
res["P2"] = certify(lambda z: g(z, z), ((M(1)/50, M(2)/5), None), -1)
# ---- P3: X>0 on {min>=eps, max>=ell} = [eps,1]x[ell,1]  U  [ell,1]x[eps,1]
res["P3a"] = certify(X, ((M("0.0199"), M(1)), (M("0.3499"), M(1))), +1)   # starts below 1/50 and 7/20: no binary sliver uncovered
res["P3b"] = certify(X, ((M("0.3499"), M(1)), (M("0.0199"), M(1))), +1)
# ---- deliberate-error controls (must FAIL)
res["ctrl_X_on_strip"] = certify(X, ((M("0.001"), M(1)/50), (M("0.2"), M(1))), +1, maxdepth=14)
res["ctrl_g_beyond_qstar"] = certify(g, ((M("0.024"), M("0.03")), (ylo, M(1))), -1, maxdepth=14)
for k, v in res.items():
    print(f"{k:22s} certified={v[0]}  boxes={v[1]}  fail_box={v[2]}")
ok = all(res[k][0] for k in ["P1a", "P1b", "P1c_spot", "P2", "P3a", "P3b"]) and not res["ctrl_X_on_strip"][0] and not res["ctrl_g_beyond_qstar"][0]
print("total boxes", sum(v[1] for k, v in res.items() if not k.startswith("ctrl")), "time %.0fs" % (time.time()-t0))
print("CERTIFIED" if ok else "NOT CERTIFIED")
