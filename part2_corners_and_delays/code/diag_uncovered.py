"""Why do the remaining boxes of Theorem 9.22 fail?  (diagnostic, not part of any proof)
Sample points from the uncertified boxes left after pass r3 (volume-weighted), and at each POINT (degenerate box)
search widely over the constants (p, alpha, sigma, ell) and over partition sizes (N, M) for a choice that passes
cover_mid.check_box.  A point with no passing choice is a limit of the Lemma 9.21 conditions themselves (at this
search resolution), not of box size or of the heuristic choice.
Usage: python diag_uncovered.py <n_points> <seed>"""
import json, sys, random, math
from multiprocessing import Pool
import numpy as np
import cover_mid as CM

def admissible_point(b, rng):
    for _ in range(2000):
        x = {k: rng.uniform(*b[k]) for k in ("g", "rho", "eta", "tau")}
        if x["rho"] > (1 - x["tau"]) * x["eta"]: return x
    return None

def search(x, N=16, M=40):
    g, rho, eta, tau = x["g"], x["rho"], x["eta"], x["tau"]
    box = {k: [x[k], x[k]] for k in x}
    R0 = (1 - g) * (rho - tau * eta * eta) + g * (1 + rho - eta)
    if R0 <= 0: return None, {"R0<=0": 1}
    s0 = (g * rho ** g / R0) ** (1 / (1 - g))
    pmax = (2 - g) / (1 - g)
    amax = 0.999 / ((1 + rho) * tau ** (1 / (1 - g)))
    why = {}
    best = None
    for p in 1 + (min(pmax, 40) - 1) * np.linspace(0.02, 0.98, 25):
        for sf in (1.0005, 1.01, 1.05, 1.2, 1.5, 2.0, 3.0):
            sg = sf * s0
            for af in np.geomspace(1e-4, 1, 25):
                al = af * amax
                if al <= sg: continue
                for lf in (0.2, 0.5, 0.8, 0.95, 0.999):
                    ell = lf / (1 + rho)
                    if sg / (ell * al) >= 1: continue
                    ok, w = CM.check_box(box, dict(p=float(p), alpha=float(al), sigma=float(sg), ell=float(ell)), N=N, M=M)
                    if ok: return dict(p=float(p), alpha=float(al), sigma=float(sg), ell=float(ell), sf=sf, af=float(af), lf=lf), why
                    why[w[:1] if w[0] in "GK" else w] = why.get(w[:1] if w[0] in "GK" else w, 0) + 1
    return None, why

def work(arg):
    x, = arg
    r16, why = search(x)
    r64 = None
    if r16 is None: r64, _ = search(x, N=64, M=160)
    return x, r16, r64, why

if __name__ == "__main__":
    n = int(sys.argv[1]); rng = random.Random(int(sys.argv[2]))
    F = json.load(open("../logs/cover_refine_r3.json"))["failed"]
    F = [f[0] if isinstance(f, list) else f for f in F]
    xg, wg = np.polynomial.legendre.leggauss(8)
    def adm_vol(b):   # same formula as cover_volume.adm_vol (that module runs on import)
        r0, r1 = b["rho"]; e0, e1 = b["eta"]; t0, t1 = b["tau"]; g0, g1 = b["g"]
        E = (e0 + e1) / 2 + (e1 - e0) / 2 * xg; T = (t0 + t1) / 2 + (t1 - t0) / 2 * xg
        W = np.outer(wg, wg) * (e1 - e0) / 2 * (t1 - t0) / 2
        return (g1 - g0) * float((np.clip(r1 - np.maximum(r0, np.outer(E, 1 - T)), 0, None) * W).sum())
    w = np.array([adm_vol(b) for b in F]); w /= w.sum()
    idx = np.random.default_rng(int(sys.argv[2])).choice(len(F), size=n, p=w)
    pts = [admissible_point(F[i], rng) for i in idx]
    pts = [p for p in pts if p]
    def _init(): pass
    with Pool(10) as P:
        res = P.map(work, [(p,) for p in pts])
    out = []
    for x, r16, r64, why in res:
        out.append(dict(x=x, ok16=r16 is not None, ok64=r64 is not None, choice=r16 or r64, why=why))
    json.dump(out, open("../logs/diag_uncovered.json", "w"), indent=0)
    n16 = sum(o["ok16"] for o in out); n64 = sum((not o["ok16"]) and o["ok64"] for o in out)
    print("points", len(out), "pass with wide search N=16,M=40:", n16, "pass only with N=64,M=160:", n64, "no choice found:", len(out) - n16 - n64)
    from collections import Counter
    C = Counter()
    for o in out:
        if not o["ok16"] and not o["ok64"]: C.update({k: v for k, v in o["why"].items()})
    print("failure reasons summed over no-choice points:", dict(C.most_common(8)))
    for o in out:
        if o["ok16"]: print("ok16", {k: round(v, 3) for k, v in o["x"].items()}, {k: (round(v, 4) if isinstance(v, float) else v) for k, v in o["choice"].items()})
    for o in out:
        if not o["ok16"] and not o["ok64"]: print("NONE", {k: round(v, 3) for k, v in o["x"].items()})
