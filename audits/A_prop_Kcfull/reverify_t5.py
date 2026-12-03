"""Audit A_prop_Kcfull, item 5: independent re-verification of certified boxes of logs/cover_refine_t5.json.
Written from the manuscript text (Lemma lem:Cfree + the (Kc**) paragraph after it, Prop. prop:Kcfull), not from the
project's code.  mpmath.iv at 200 bits; every power b^e is exp(e*log(b)) on intervals (iv.exp / iv.log are outward-rounded),
never iv '**' with a fractional exponent.  f1 is bounded below by the smaller of each term's enclosures at Q^- and at Q^+
(the proposition's own definition), not by the code's interval over [Q^-,Q^+].  Single process.
Usage: python reverify_t5.py <json> [n=100] [seed]"""
import json, random, sys, time
from mpmath import iv, mpf
iv.prec = 200
BMULT = 1   # control hook: multiplies B (default 1 = the real check)

def I(a, b=None):
    return iv.mpf([a, a if b is None else b])

def pw(b, e):
    assert b.a > 0, "non-positive base"
    return iv.exp(e * iv.log(b))

def pos(z):
    return iv.mpf([max(mpf(0), z.a), max(mpf(0), z.b)])

def lo(z): return z.a
def hi(z): return z.b

def check(box, ch):
    g = I(*box["g"]); rho = I(*box["rho"]); eta = I(*box["eta"]); tau = I(*box["tau"])
    p = I(ch["p"]); al = I(ch["alpha"]); sg = I(ch["sigma"]); ell = I(ch["ell"])
    N = int(ch.get("N", 16)); M = int(ch.get("M", 40))
    one = I(1); two = I(2)
    glo = I(box["g"][0])
    # side conditions
    if not (lo(p) > 1 and hi(p) < lo((two - glo) / (one - glo))): return False, "p"
    if not hi(ell * (one + rho)) < 1: return False, "ell"
    Kmax = pw(tau, one / (one - g))
    if not hi(al * Kmax * (one + rho)) < 1: return False, "alphaKmax"
    theta = sg / (ell * al)
    if not hi(theta) < 1: return False, "theta"
    x1max = Kmax * sg / ell
    if not hi(x1max) < 1: return False, "x1max"
    # (Xs): g rho^g sigma^(g-1) < R0
    R0 = (one - g) * (rho - tau * eta * eta) + g * (one + rho - eta)
    if not hi(g * pw(rho, g) * pw(sg, g - one)) < lo(R0): return False, "Xs"
    # (Gc_j), N equal pieces of [0, u_m]
    um = rho / (one + rho)
    d3 = lambda u: rho - (one + rho) * u
    d2 = lambda u: (rho - eta) - (one + rho - eta) * u
    d1 = lambda u: (rho - eta) - (one + rho - two * eta) * u
    for j in range(1, N + 1):
        ul = um * I(j - 1) / I(N); uh = um * I(j) / I(N)
        lhs = pw(rho, g) * pw(al, g - one) * pw(uh, (p - one) * (g - one)) * pw(one - uh, g)
        fac = one - al * Kmax * pw(uh, p)
        if not lo(fac) > 0: return False, "fac"
        d1m = iv.mpf([max(lo(d1(ul)), lo(d1(uh))), max(hi(d1(ul)), hi(d1(uh)))])
        rhs = pw(fac, g - one) * (tau * pos(d3(ul)) + (tau * pos(d1m) + (one - two * tau) * pos(d2(ul)))
                                   * pw(uh / (uh + eta * (one - uh)), one - g))
        if not lo(lhs) > hi(rhs): return False, "G%d" % j
    # (Kc**) scaled
    base = I(BMULT) * g * pw(rho, g) * pw(sg / ell, g - one)
    th1p = pw(theta, one / p)
    f3 = lambda Q: pw(Q, g - two) * ((one - g) * rho + g * (one + rho) * Q)
    f2 = lambda Q: pw(Q, g - two) * ((one - g) * rho + g * (one + rho - eta) * Q)
    t1 = lambda Q: (one - g) * (rho - eta * eta) * pw(Q, g - two)
    t2 = lambda Q: g * (one + rho - two * eta) * pw(Q, g - one)
    prev_e = None
    for i in range(M + 1):
        e = I(-8) + I(8 * i) / I(M)
        te = pw(I(10), e)
        r = th1p * pw(I(10), e / p)
        if not hi(r) < 1: return False, "r"
        S = rho * x1max * te + r            # upper bound for rho x + r(x)
        Qm = eta * (one - x1max * te)       # lower bound for Q^-
        if not lo(Qm) > 0: return False, "Qm"
        Qp = S + eta
        f1u = I(min(lo(t1(Qm)), lo(t1(Qp)))) + I(min(lo(t2(Qm)), lo(t2(Qp))))   # degenerate intervals, outward-rounded sum
        L = tau * f3(S) + (one - two * tau) * f2(S + eta) + tau * f1u
        if i == 0:
            B = base * pw(te, g - one) * pw(one - r, g - one)
            k3 = tau * (one - g) * rho * pw(S, g - two)
            if not (lo(k3) > hi(B)): return False, "K0a"
            if not lo(L - B) > 0: return False, "K0b"
        else:
            B = base * pw(prev_te, g - one) * pw(one - r, g - one)
            if not lo(L - B) > 0: return False, "K%d" % i
        prev_te = te
    return True, "ok"

if __name__ == "__main__":
    src = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 100; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 11
    items = json.load(open(src))["certified"]
    random.seed(seed); pick = random.sample(items, min(n, len(items)))
    t0 = time.time(); bad = []; nm = {}
    for box, ch in pick:
        ok, why = check(box, ch)
        nm[(ch.get("N"), ch.get("M"))] = nm.get((ch.get("N"), ch.get("M")), 0) + 1
        if not ok: bad.append((box, ch, why))
    print("checked", len(pick), "of", len(items), "N,M counts", nm, "failed", len(bad), "time %.0fs" % (time.time() - t0))
    for b in bad[:20]: print("FAIL", b)
