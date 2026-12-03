"""Diagnostic (float intervals, NOT a proof): does keeping the full brackets of eq. (X) rescue the 29 'NONE' points?
Exact X/gamma = C g rho^g (xy)^(g-1) + tau f1(Q1) + (1-2tau) f2(Q2) + tau f3(Q3), with
  f3(Q) = Q^(g-2)[(1-g)rho + g(1+rho)Q],  f2(Q) = Q^(g-2)[(1-g)rho + g(1+rho-eta)Q],  f1(Q) = Q^(g-2)[(1-g)(rho-eta^2) + g(1+rho-2eta)Q].
f3, f2 are decreasing in Q (1+rho-eta > 0), so they are bounded below at the upper bounds Q3 <= rho x + r, Q2 <= Q3 + eta.
(Kc*) keeps only the (1-g)rho parts and replaces tau f1 by -P.  Variant 'full' keeps f3, f2 whole and bounds tau f1 below
over Q1 in [eta(1-x), rho x + r + eta] by naive interval evaluation.  Same constant search as diag_K.py."""
import numpy as np
from multiprocessing import Pool
import cover_mid as CM
from cover_mid import I

def kchain(box, ch, M=40, full=True):
    g, rho, eta, tau = (I(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = ch["p"], ch["alpha"], ch["sigma"], ch["ell"]; one = I(1.0); ellI = I(ell)
    Kmax = tau.pw(one / (one - g)); theta = I(sg) / (ellI * I(al))
    x1max = Kmax * I(sg) / ellI; th1p = theta.pw(one / I(p))
    base = g * rho.pw(g) * (I(sg) / ellI).pw(g - one)
    f3 = lambda Q: Q.pw(g - 2) * ((one - g) * rho + g * (one + rho) * Q)
    f2 = lambda Q: Q.pw(g - 2) * ((one - g) * rho + g * (one + rho - eta) * Q)
    def f1(Qlo, Qhi):
        Q = I(Qlo.lo, Qhi.hi)
        return (one - g) * (rho - eta * eta) * Q.pw(g - 2) + g * (one + rho - 2 * eta) * Q.pw(g - one)
    q = eta * (one - x1max) * (one - th1p)
    P = tau * ((one - g) * (eta * eta - rho).pos() * q.pw(g - 2) + g * (2 * eta - one - rho).pos() * q.pw(g - one))
    prev = None
    for i in range(M + 1):
        e = -8 + 8 * i / M
        te = I(10.0).pw(I(e)); r = th1p * I(10.0).pw(I(e / p))
        if not r.hi < 1: return False, "r"
        Q3h = rho * x1max * te + r; Q2h = Q3h + eta
        if full:
            pos = tau * f3(Q3h) + (one - 2 * tau) * f2(Q2h) + tau * f1(eta * (one - x1max * te), Q3h + eta)
        else:
            pos = tau * (one - g) * rho * Q3h.pw(g - 2) + (one - 2 * tau) * (one - g) * rho * Q2h.pw(g - 2) - P
        if i == 0:
            B = base * te.pw(g - one) * (one - r).pw(g - one)
            # below x^(0): ratio argument needs k3-type term alone to beat B; keep the (Kc*_0) form for that part
            k3 = tau * (one - g) * rho * Q3h.pw(g - 2)
            if not (k3.lo > B.hi and (pos - B).lo > 0): return False, "K0"
        else:
            B = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (pos - B).lo > 0: return False, "K e=%.2f" % e
        prev = te
    return True, "ok"

def check(box, ch, N=16, M=40, full=True):
    ok, why = CM.check_box(box, ch, N=N, M=1)
    if not ok and not why.startswith("K"): return False, why
    return kchain(box, ch, M, full)

def search(x, N=16, M=40, full=True):
    g, rho, eta, tau = x["g"], x["rho"], x["eta"], x["tau"]
    box = {k: [x[k], x[k]] for k in x}
    R0 = (1 - g) * (rho - tau * eta * eta) + g * (1 + rho - eta)
    s0 = (g * rho ** g / R0) ** (1 / (1 - g)); pmax = (2 - g) / (1 - g); amax = 0.999 / ((1 + rho) * tau ** (1 / (1 - g)))
    for p in 1 + (min(pmax, 40) - 1) * np.linspace(0.02, 0.98, 25):
        for sf in (1.0005, 1.01, 1.05, 1.2, 1.5, 2.0, 3.0):
            for af in np.geomspace(1e-4, 1, 25):
                al = af * amax; sg = sf * s0
                if al <= sg: continue
                for lf in (0.2, 0.5, 0.8, 0.95, 0.999):
                    ell = lf / (1 + rho)
                    if sg / (ell * al) >= 1: continue
                    ch = dict(p=float(p), alpha=float(al), sigma=float(sg), ell=float(ell))
                    if check(box, ch, N, M, full)[0]: return ch
    return None

def job(x):
    return x, search(x, full=False) is not None, search(x, full=True), search(x, N=64, M=160, full=True)

if __name__ == "__main__":
    lines = open("../logs/diag_uncovered.log").read().splitlines()
    none = [eval(l[5:]) for l in lines if l.startswith("NONE")]
    with Pool(10) as P: res = P.map(job, none)
    for x, b, f, f64 in res: print({k: round(v, 3) for k, v in x.items()}, "base", b, "full", f is not None, "full64", f64 is not None, f)
    print("SUMMARY", len(res), "base", sum(r[1] for r in res), "full", sum(r[2] is not None for r in res), "full N64/M160", sum(r[3] is not None for r in res))
