"""Which part of (K*) blocks the 'NONE' points of diag_uncovered?  (diagnostic, float, not a proof)
For each point, search the same wide grid of constants as diag_uncovered, with variants of the (K*) chain:
  base   : as in cover_mid.check_box (N=16, M=40)
  noP    : penalty P (the terms from eta^2 > rho and 2 eta > 1 + rho) set to zero
  fineM  : M = 400 grid exponents instead of 40
  noB    : the X* term B (Bup, B0) set to zero
and record, for 'base', the binding K index at the choice that gets furthest."""
import sys, numpy as np
from multiprocessing import Pool
import cover_mid as CM
from cover_mid import I, imax

def check(box, ch, N=16, M=40, killP=False, killB=False):
    ok, why = CM.check_box(box, ch, N=N, M=1)   # non-K conditions; K failures are re-done below
    if not ok and not why.startswith("K"): return False, why
    g, rho, eta, tau = (I(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = ch["p"], ch["alpha"], ch["sigma"], ch["ell"]; one = I(1.0); ellI = I(ell)
    Kmax = tau.pw(one / (one - g)); theta = I(sg) / (ellI * I(al))
    x1max = Kmax * I(sg) / ellI; th1p = theta.pw(one / I(p)); q = eta * (one - x1max) * (one - th1p)
    if not q.lo > 0: return False, "q"
    P = tau * ((one - g) * (eta * eta - rho).pos() * q.pw(g - 2) + g * (2 * eta - one - rho).pos() * q.pw(g - one))
    if killP: P = I(0.0)
    base = g * rho.pw(g) * (I(sg) / ellI).pw(g - one)
    if killB: base = I(0.0)
    prev = None
    for i in range(M + 1):
        e = -8 + 8 * i / M
        te = I(10.0).pw(I(e)); tep = I(10.0).pw(I(e / p)); r = th1p * tep
        if not r.hi < 1: return False, "r"
        k3 = tau * (one - g) * rho * (rho * x1max * te + r).pw(g - 2)
        k2 = (one - 2 * tau) * (one - g) * rho * (rho * x1max * te + r + eta).pw(g - 2)
        if i == 0:
            B0 = base * te.pw(g - one) * (one - r).pw(g - one)
            if not ((k3.lo > B0.hi or killB) and (k3 - B0 + k2).lo > P.hi): return False, "K0 e=%.2f" % e
        else:
            Bup = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (k3 + k2).lo > (Bup + P).hi: return False, "K e=%.2f" % e
        prev = te
    return True, "ok"

def search(x, **kw):
    g, rho, eta, tau = x["g"], x["rho"], x["eta"], x["tau"]
    box = {k: [x[k], x[k]] for k in x}
    R0 = (1 - g) * (rho - tau * eta * eta) + g * (1 + rho - eta)
    s0 = (g * rho ** g / R0) ** (1 / (1 - g)); pmax = (2 - g) / (1 - g); amax = 0.999 / ((1 + rho) * tau ** (1 / (1 - g)))
    whys = {}
    for p in 1 + (min(pmax, 40) - 1) * np.linspace(0.02, 0.98, 25):
        for sf in (1.0005, 1.01, 1.05, 1.2, 1.5, 2.0, 3.0):
            for af in np.geomspace(1e-4, 1, 25):
                al = af * amax; sg = sf * s0
                if al <= sg: continue
                for lf in (0.2, 0.5, 0.8, 0.95, 0.999):
                    ell = lf / (1 + rho)
                    if sg / (ell * al) >= 1: continue
                    ok, w = check(box, dict(p=float(p), alpha=float(al), sigma=float(sg), ell=float(ell)), **kw)
                    if ok: return True, whys
                    whys[w] = whys.get(w, 0) + 1
    return False, whys

def job(x):
    out = {}
    for name, kw in (("base", {}), ("noP", dict(killP=True)), ("noB", dict(killB=True)), ("fineM", dict(M=400))):
        ok, whys = search(x, **kw); out[name] = ok
        if name == "base": out["base_whys"] = sorted(whys.items(), key=lambda t: -t[1])[:4]
    return x, out

if __name__ == "__main__":
    lines = open("../logs/diag_uncovered.log").read().splitlines()
    none = [eval(l[5:]) for l in lines if l.startswith("NONE")]
    with Pool(10) as P:
        res = P.map(job, none)
    tot = {k: 0 for k in ("base", "noP", "noB", "fineM")}
    for x, o in res:
        for k in tot: tot[k] += o[k]
        print({k: round(v, 3) for k, v in x.items()}, "eta^2-rho=%.3f 2eta-1-rho=%.3f" % (x["eta"] ** 2 - x["rho"], 2 * x["eta"] - 1 - x["rho"]),
              {k: o[k] for k in tot}, o["base_whys"])
    print("SUMMARY of", len(res), "NONE points, number that pass:", tot)
