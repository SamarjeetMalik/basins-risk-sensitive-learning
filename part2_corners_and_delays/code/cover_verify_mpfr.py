"""Proof-grade re-verification of the cover (Theorem 9.22) with MPFR directed rounding (gmpy2).
Every operation, including exp/log/pow, is computed by MPFR with RoundDown for lower ends and RoundUp for
upper ends; MPFR guarantees correct rounding in each mode, so the results are rigorous enclosures.
The conditions are those of Lemma 9.21, exactly as in cover_mid.check_box (with the N, M stored in each choice, default 16, 40), except that the exponent e/p in
10^(e/p) is now an interval quotient (audit A1 add. 11).  Input: the stored (box, choice) pairs."""
import gmpy2, json, sys, time
from gmpy2 import mpfr
from multiprocessing import Pool
PREC = 80
DN = gmpy2.context(precision=PREC, round=gmpy2.RoundDown)
UP = gmpy2.context(precision=PREC, round=gmpy2.RoundUp)
def _d(f, *a):
    with gmpy2.local_context(DN): return f(*a)
def _u(f, *a):
    with gmpy2.local_context(UP): return f(*a)
class J:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        if hi is None: hi = lo
        s.lo = _d(mpfr, lo); s.hi = _u(mpfr, hi)
    @staticmethod
    def c(x): return x if isinstance(x, J) else J(x)
    def __add__(s, o):
        o = J.c(o); r = J.__new__(J); r.lo = _d(lambda a, b: a + b, s.lo, o.lo); r.hi = _u(lambda a, b: a + b, s.hi, o.hi); return r
    __radd__ = __add__
    def __neg__(s):
        r = J.__new__(J); r.lo = -s.hi; r.hi = -s.lo; return r
    def __sub__(s, o):
        o = J.c(o); r = J.__new__(J); r.lo = _d(lambda a, b: a - b, s.lo, o.hi); r.hi = _u(lambda a, b: a - b, s.hi, o.lo); return r
    def __rsub__(s, o): return J.c(o) - s
    def __mul__(s, o):
        o = J.c(o); P = [(s.lo, o.lo), (s.lo, o.hi), (s.hi, o.lo), (s.hi, o.hi)]
        r = J.__new__(J); r.lo = min(_d(lambda a, b: a * b, a, b) for a, b in P); r.hi = max(_u(lambda a, b: a * b, a, b) for a, b in P); return r
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = J.c(o); assert o.lo > 0 or o.hi < 0
        P = [(s.lo, o.lo), (s.lo, o.hi), (s.hi, o.lo), (s.hi, o.hi)]
        r = J.__new__(J); r.lo = min(_d(lambda a, b: a / b, a, b) for a, b in P); r.hi = max(_u(lambda a, b: a / b, a, b) for a, b in P); return r
    def __rtruediv__(s, o): return J.c(o) / s
    def pw(s, e):
        e = J.c(e); assert s.lo > 0
        P = [(b, x) for b in (s.lo, s.hi) for x in (e.lo, e.hi)]   # b^x monotone in b and in x (b>0): extremes at corners
        r = J.__new__(J); r.lo = min(_d(lambda a, z: a ** z, b, x) for b, x in P); r.hi = max(_u(lambda a, z: a ** z, b, x) for b, x in P); return r
    def pos(s):
        r = J.__new__(J); r.lo = max(mpfr(0), s.lo); r.hi = max(mpfr(0), s.hi); return r
def jmax(a, b):
    r = J.__new__(J); r.lo = max(a.lo, b.lo); r.hi = max(a.hi, b.hi); return r

def check(box, ch, N=16, M=40):
    g, rho, eta, tau = (J(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = J(ch["p"]), J(ch["alpha"]), J(ch["sigma"]), J(ch["ell"])
    one = J(1)
    pmax = (J(2) - J(box["g"][0])) / (J(1) - J(box["g"][0]))
    if not (p.lo > 1 and p.hi < pmax.lo): return False, "p"
    if not (ell * (one + rho)).hi < 1: return False, "ell"
    Kmax = tau.pw(one / (one - g))
    if not (al * Kmax * (one + rho)).hi < 1: return False, "alpha size"
    theta = sg / (ell * al)
    if not theta.hi < 1: return False, "theta"
    R0 = (one - g) * (rho - tau * eta * eta) + g * (one + rho - eta)
    if not (g * rho.pw(g) * sg.pw(g - one)).hi < R0.lo: return False, "Xs"
    um = rho / (one + rho)
    d3 = lambda u: rho - (one + rho) * u
    d2 = lambda u: (rho - eta) - (one + rho - eta) * u
    d1 = lambda u: (rho - eta) - (one + rho - J(2) * eta) * u
    for j in range(1, N + 1):
        ul = um * (J(j - 1) / J(N)); uh = um * (J(j) / J(N))
        L = rho.pw(g) * al.pw(g - one) * (uh.pw((p - one) * (g - one)) if j > 0 else one) * (one - uh).pw(g)
        fac = one - al * Kmax * uh.pw(p)
        if not fac.lo > 0: return False, "fac"
        Rb = tau * d3(ul).pos() + (tau * jmax(d1(ul), d1(uh)).pos() + (one - J(2) * tau) * d2(ul).pos()) * (uh / (uh + eta * (one - uh))).pw(one - g)
        if not L.lo > (fac.pw(g - one) * Rb).hi: return False, "G%d" % j
    x1max = Kmax * sg / ell
    th1p = theta.pw(one / p)
    q = eta * (one - x1max) * (one - th1p)
    if not q.lo > 0: return False, "q"
    P = tau * ((one - g) * (eta * eta - rho).pos() * q.pw(g - J(2)) + g * (J(2) * eta - one - rho).pos() * q.pw(g - one))
    base = g * rho.pw(g) * (sg / ell).pw(g - one)
    prev = None
    for i in range(M + 1):
        e = J(-8) + J(8 * i) / J(M)            # exact-enough interval for the grid exponent (consistent across pieces)
        te = J(10).pw(e); tep = J(10).pw(e / p)
        r = th1p * tep
        if not r.hi < 1: return False, "r"
        k3 = tau * (one - g) * rho * (rho * x1max * te + r).pw(g - J(2))
        k2 = (one - J(2) * tau) * (one - g) * rho * (rho * x1max * te + r + eta).pw(g - J(2))
        if i == 0:
            B0 = base * te.pw(g - one) * (one - r).pw(g - one)
            if not (k3.lo > B0.hi and (k3 - B0 + k2).lo > P.hi): return False, "K0"
        else:
            Bup = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (k3 + k2).lo > (Bup + P).hi: return False, "K%d" % i
        prev = te
    return True, "ok"

def work(item):
    box, ch = item
    ok, why = check(box, ch, N=int(ch.get("N", 16)), M=int(ch.get("M", 40)))   # pass 4 stores N, M; earlier passes used 16, 40
    return ok, why, box
if __name__ == "__main__":
    src = sys.argv[1]; d = json.load(open(src)); items = d.get("certified", d.get("ok", []))
    t0 = time.time(); bad = []
    with Pool(10) as P:
        for k, (ok, why, box) in enumerate(P.imap_unordered(work, items, chunksize=16)):
            if not ok: bad.append((box, why))
            if k % 2000 == 0: print(k, len(items), "%.0fs" % (time.time() - t0), "not re-verified so far", len(bad), flush=True)
    print("DONE", src, "boxes", len(items), "re-verified with MPFR", len(items) - len(bad), "failed", len(bad), "time %.0fs" % (time.time() - t0))
    json.dump(bad, open(src.replace(".json", "_mpfr_failed.json"), "w"))
