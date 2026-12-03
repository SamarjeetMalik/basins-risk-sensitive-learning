"""Open problem 3^6: computer-assisted proof that Theorem 9.13 + Prop 9.17 apply for EVERY
(gamma, rho, eta, tau) in a compact box and EVERY C in (-tau, 0) with rho(1+C) > (1-tau) eta.

Scaled, C-free sufficient conditions (K = |C|^(1/(1-g)) <= Kmax = tau^(1/(1-g)); a = K alpha, s = K sigma,
x1 = s/ell, theta = x1/a = sigma/(ell alpha)).  For one fixed choice (p, alpha, sigma, ell) per parameter box:
 (Xs)  g rho^g sigma^(g-1) < R0 = (1-g)(rho - tau eta^2) + g(1+rho-eta)
 (Gj)  rho^g alpha^(g-1) u_j^((p-1)(g-1)) (1-u_j)^g >
       (1 - alpha Kmax u_j^p)^(g-1) [tau d3(u_{j-1})^+ + (tau max(d1(u_{j-1}),d1(u_j))^+ + (1-2tau) d2(u_{j-1})^+) (u_j/(u_j+eta(1-u_j)))^(1-g)]
       u_j = u_m j/N, u_m = rho/(1+rho)
 (K*)  with e_i = -8 + 8i/M, x^(i) = x1 10^(e_i), r_i = theta^(1/p) 10^(e_i/p), x1 <= x1max = Kmax sigma/ell:
       k3_i >= tau(1-g)rho (rho x1max 10^(e_i) + r_i)^(g-2),  k2_i >= (1-2tau)(1-g)rho (rho x1max 10^(e_i) + r_i + eta)^(g-2)
       B_i  = g rho^g (sigma/ell)^(g-1) 10^(e_i (g-1)) (1-r_i)^(g-1),     Bup_i = g rho^g (sigma/ell 10^(e_{i-1}))^(g-1)(1-r_i)^(g-1)
       q   >= eta (1 - x1max)(1 - theta^(1/p)),  P = tau[(1-g)(eta^2-rho)^+ q^(g-2) + g(2eta-1-rho)^+ q^(g-1)]
       piece 0: k3_0 > B_0 and k3_0 - B_0 + k2_0 > P;  piece i>=1: k3_i + k2_i > Bup_i + P
 side: theta < 1, alpha Kmax < 1/(1+rho), ell < 1/(1+rho), 1 < p < (2-g)/(1-g).
Interval arithmetic: own implementation on Python floats with outward rounding (math.nextafter, 2 ulps per op);
cross-checked against mpmath.iv on random boxes (see check_cover_mid.py)."""
import math, sys, time, json
NA = math.nextafter
def dn(x, k=2):
    for _ in range(k): x = NA(x, -math.inf)
    return x
def up(x, k=2):
    for _ in range(k): x = NA(x, math.inf)
    return x
class I:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        if hi is None: hi = lo
        s.lo, s.hi = lo, hi
    def __add__(s, o):
        o = o if isinstance(o, I) else I(o)
        return I(dn(s.lo + o.lo), up(s.hi + o.hi))
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o):
        o = o if isinstance(o, I) else I(o)
        return I(dn(s.lo - o.hi), up(s.hi - o.lo))
    def __rsub__(s, o): return I(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, I) else I(o)
        c = (s.lo*o.lo, s.lo*o.hi, s.hi*o.lo, s.hi*o.hi)
        return I(dn(min(c)), up(max(c)))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = o if isinstance(o, I) else I(o)
        assert o.lo > 0 or o.hi < 0, "division by interval containing 0"
        c = (s.lo/o.lo, s.lo/o.hi, s.hi/o.lo, s.hi/o.hi)
        return I(dn(min(c)), up(max(c)))
    def __rtruediv__(s, o): return I(o)/s
    def pw(s, e):  # positive base, exponent e an interval or float
        assert s.lo > 0, "pow of non-positive base"
        e = e if isinstance(e, I) else I(e)
        c = [b**x for b in (s.lo, s.hi) for x in (e.lo, e.hi)]
        return I(dn(min(c), 4), up(max(c), 4))
    def pos(s): return I(max(0.0, s.lo), max(0.0, s.hi))
def imax(a, b): return I(max(a.lo, b.lo), max(a.hi, b.hi))

def check_box(box, ch, N=16, M=40):
    """box: dict of (lo,hi) for g,rho,eta,tau; ch: choice dict p, alpha, sigma, ell. Returns (ok, reason)."""
    g, rho, eta, tau = (I(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = ch["p"], ch["alpha"], ch["sigma"], ch["ell"]
    if not (1 < p and p < (2 - box["g"][0]) / (1 - box["g"][0]) * (1 - 1e-12)): return False, "p"
    one = I(1.0)
    ellI = I(ell)
    if not (ellI * (one + rho)).hi < 1: return False, "ell"
    Kmax = tau.pw(one / (one - g))
    if not (I(al) * Kmax * (one + rho)).hi < 1: return False, "alpha size"
    theta = I(sg) / (ellI * I(al))
    if not theta.hi < 1: return False, "theta"
    # (Xs)
    R0 = (one - g) * (rho - tau * eta * eta) + g * (one + rho - eta)
    if not (g * rho.pw(g) * I(sg).pw(g - one)).hi < R0.lo: return False, "Xs"
    # (Gj)
    um = rho / (one + rho)
    d3 = lambda u: rho - (one + rho) * u
    d2 = lambda u: (rho - eta) - (one + rho - eta) * u
    d1 = lambda u: (rho - eta) - (one + rho - 2 * eta) * u
    for j in range(1, N + 1):
        ul = um * I((j - 1) / N); uh = um * I(j / N)
        L = rho.pw(g) * I(al).pw(g - one) * uh.pw((I(p) - one) * (g - one)) * (one - uh).pw(g)
        fac = one - I(al) * Kmax * uh.pw(I(p))
        if not fac.lo > 0: return False, "fac"
        Rb = tau * d3(ul).pos() + (tau * imax(d1(ul), d1(uh)).pos() + (one - 2 * tau) * d2(ul).pos()) * (uh / (uh + eta * (one - uh))).pw(one - g)
        R = fac.pw(g - one) * Rb
        if not L.lo > R.hi: return False, "G%d" % j
    # (K*)
    x1max = Kmax * I(sg) / ellI
    th1p = theta.pw(one / I(p))
    q = eta * (one - x1max) * (one - th1p)
    if not q.lo > 0: return False, "q"
    P = tau * ((one - g) * (eta * eta - rho).pos() * q.pw(g - 2) + g * (2 * eta - one - rho).pos() * q.pw(g - one))
    base = g * rho.pw(g) * (I(sg) / ellI).pw(g - one)
    prev = None
    for i in range(M + 1):
        e = -8 + 8 * i / M
        te = I(10.0).pw(I(e)); tep = I(10.0).pw(I(e / p))
        r = th1p * tep
        if not r.hi < 1: return False, "r"
        k3 = tau * (one - g) * rho * (rho * x1max * te + r).pw(g - 2)
        k2 = (one - 2 * tau) * (one - g) * rho * (rho * x1max * te + r + eta).pw(g - 2)
        if i == 0:
            B0 = base * te.pw(g - one) * (one - r).pw(g - one)
            if not (k3.lo > B0.hi and (k3 - B0 + k2).lo > P.hi): return False, "K0"
        else:
            Bup = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (k3 + k2).lo > (Bup + P).hi: return False, "K%d" % i
        prev = te
    return True, "ok"

# ---------- choice (floating point; the interval check decides) ----------
import numpy as np
def _amax(g, rho, eta, tau, p, N=16):
    um = rho / (1 + rho); j = np.arange(1, N + 1); ul = um * (j - 1) / N; uh = um * j / N
    d1 = lambda u: (rho - eta) - (1 + rho - 2 * eta) * u
    B = tau * np.maximum(0, rho - (1 + rho) * ul) + (tau * np.maximum(0, np.maximum(d1(ul), d1(uh))) + (1 - 2 * tau) * np.maximum(0, (rho - eta) - (1 + rho - eta) * ul)) * (uh / (uh + eta * (1 - uh))) ** (1 - g)
    need = np.max(B / (rho ** g * uh ** ((p - 1) * (g - 1)) * (1 - uh) ** g))
    return need ** (1 / (g - 1)) if need > 0 else 1e6
def _kmargin(g, rho, eta, tau, p, alpha, sigma, ell, M=40):
    th = sigma / (ell * alpha)
    if th >= 1: return -1
    x1max = tau ** (1 / (1 - g)) * sigma / ell
    e = -8 + 8 * np.arange(M + 1) / M; te = 10.0 ** e; r = th ** (1 / p) * 10.0 ** (e / p)
    if r.max() >= 1: return -1
    k3 = tau * (1 - g) * rho * (rho * x1max * te + r) ** (g - 2); k2 = (1 - 2 * tau) * (1 - g) * rho * (rho * x1max * te + r + eta) ** (g - 2)
    base = g * rho ** g * (sigma / ell) ** (g - 1)
    q = eta * (1 - x1max) * (1 - th ** (1 / p)); P = tau * ((1 - g) * max(0, eta * eta - rho) * q ** (g - 2) + g * max(0, 2 * eta - 1 - rho) * q ** (g - 1))
    B0 = base * te[0] ** (g - 1) * (1 - r[0]) ** (g - 1)
    m0 = min((k3[0] - B0) / B0, (k3[0] - B0 + k2[0] - P) / (P + B0))
    Bup = base * te[:-1] ** (g - 1) * (1 - r[1:]) ** (g - 1)
    mi = ((k3[1:] + k2[1:]) - (Bup + P)) / (Bup + P)
    return min(m0, mi.min())
SIGFAC = 1.2
AFAC = 0.9
def choose(box, N=16, M=40, nps=32):
    corners = [(gg, rr, ee, tt) for gg in box["g"] for rr in box["rho"] for ee in box["eta"] for tt in box["tau"]]
    c = tuple((v[0] + v[1]) / 2 for v in (box["g"], box["rho"], box["eta"], box["tau"]))
    R0 = min((1 - gg) * (rr - tt * ee * ee) + gg * (1 + rr - ee) for gg, rr, ee, tt in corners)
    if R0 <= 0: return None
    sigma = SIGFAC * max((gg * rr ** gg / R0) ** (1 / (1 - gg)) for gg, rr, ee, tt in corners)
    ell = 0.999 / (1 + box["rho"][1])
    glo = box["g"][0]; pmax = (2 - glo) / (1 - glo)
    best = None
    for k in range(1, nps):
        p = 1 + (min(pmax, 40) - 1) * k / nps
        am = min(_amax(gg, rr, ee, tt, p, N) for gg, rr, ee, tt in corners + [c])
        alpha = min(AFAC * am, 0.97 / ((1 + box["rho"][1]) * box["tau"][1] ** (1 / (1 - box["g"][0]))))
        mg = min(_kmargin(gg, rr, ee, tt, p, alpha, sigma, ell, M) for gg, rr, ee, tt in corners + [c])
        if best is None or mg > best[0]: best = (mg, dict(p=p, alpha=alpha, sigma=sigma, ell=ell))
    return best[1] if best and best[0] > 0 else None

def cover(box, depth=0, maxdepth=14, stats=None, out=None):
    global SIGFAC, AFAC
    for sf, af in ((1.2, 0.9), (1.5, 0.7), (1.08, 0.95), (2.0, 0.5)):
        SIGFAC, AFAC = sf, af
        ch = choose(box)
        if ch is None: continue
        ok, why = check_box(box, ch)
        if ok:
            stats["ok"] += 1; out.append((box, ch)); return
    if depth >= maxdepth:
        stats["fail"] += 1; stats["failboxes"].append((box, depth)); return
    # split widest dimension (relative to full range)
    rng = dict(g=0.9, rho=0.9, eta=0.95, tau=0.45)
    k = max(box, key=lambda kk: (box[kk][1] - box[kk][0]) / rng[kk])
    lo, hi = box[k]; m = (lo + hi) / 2
    for half in ((lo, m), (m, hi)):
        b = dict(box); b[k] = half
        # skip boxes with no admissible parameter: need rho > (1-tau) eta somewhere
        if b["rho"][1] <= (1 - b["tau"][1]) * b["eta"][0]: stats["skipped"] += 1; continue
        cover(b, depth + 1, maxdepth, stats, out)

if __name__ == "__main__":
    box = dict(g=(float(sys.argv[1]), float(sys.argv[2])), rho=(float(sys.argv[3]), float(sys.argv[4])),
               eta=(float(sys.argv[5]), float(sys.argv[6])), tau=(float(sys.argv[7]), float(sys.argv[8])))
    maxdepth = int(sys.argv[9]) if len(sys.argv) > 9 else 14
    stats = dict(ok=0, fail=0, skipped=0, failboxes=[]); out = []
    t0 = time.time(); cover(box, 0, maxdepth, stats, out)
    print("box", box, "certified boxes", stats["ok"], "failed", stats["fail"], "skipped (inadmissible)", stats["skipped"], "time %.0fs" % (time.time() - t0))
    for fb, d in stats["failboxes"][:10]: print("FAIL", fb, d)
    json.dump(dict(box=box, ok=[(b, c) for b, c in out], fail=stats["failboxes"]), open("../logs/cover_%s.json" % "_".join(sys.argv[1:9]), "w"))
