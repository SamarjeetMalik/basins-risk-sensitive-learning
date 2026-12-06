"""Cross-checks for cover_mid.py.
(1) Enclosure test of the interval operations against high-precision mpmath on random inputs.
(2) Point test: for random admissible (g,rho,eta,tau) and C in (-tau,0) inside certified boxes, the UNSCALED conditions of
    Thm 9.13 + Prop 9.17 hold at 60 digits with a = K alpha, s = K sigma (independent re-implementation via find_mp/find_mp3).
(3) Deliberate-error controls: certifying with a wrong exponent or a too-large alpha must fail."""
import random, json, sys, glob
from mpmath import mp, mpf
import cover_mid as CM
mp.dps = 60
random.seed(1)
# (1) enclosure
bad = 0
for _ in range(20000):
    a, b = sorted(random.uniform(1e-6, 3) for _ in range(2)); c, d = sorted(random.uniform(1e-6, 3) for _ in range(2))
    e = random.uniform(-3, 3)
    X, Y = CM.I(a, b), CM.I(c, d)
    for op, f in (("add", lambda u, v: u + v), ("sub", lambda u, v: u - v), ("mul", lambda u, v: u * v), ("div", lambda u, v: u / v)):
        Z = f(X, Y)
        for u in (a, b, (a + b) / 2):
            for v in (c, d, (c + d) / 2):
                t = f(mpf(u), mpf(v))
                if not (mpf(Z.lo) <= t <= mpf(Z.hi)): bad += 1
    Z = X.pw(e)
    for u in (a, b, (a + b) / 2):
        t = mpf(u) ** mpf(e)
        if not (mpf(Z.lo) <= t <= mpf(Z.hi)): bad += 1
print("(1) enclosure failures:", bad)
# (2) point test on certified boxes
import find_mp as F, find_mp3 as F3
# First-run certificates only (cover_run_main.json and the three trial covers), in sorted order so the sample is reproducible.
# The *_mpfr_failed.json files are lists, and the refinement passes are checked by cover_verify_mpfr*.py and cover_controls.py.
files = sorted(f for f in glob.glob("../logs/cover_*.json") if "refine" not in f and "union" not in f and "failed" not in f)
boxes = []
for fn in files:
    dd = json.load(open(fn))
    if isinstance(dd, dict): boxes += dd.get("ok", dd.get("certified", []))
print("point-test files:", [f.split("/")[-1] for f in files])
random.shuffle(boxes); fails = 0; n = 0
for box, ch in boxes[:300]:
    for _ in range(2):
        g, rho, eta, tau = (mpf(random.uniform(*box[k])) for k in ("g", "rho", "eta", "tau"))
        if not rho > (1 - tau) * eta: continue
        Clo = max(-tau, (1 - tau) * eta / rho - 1)
        C = Clo + (0 - Clo) * mpf(random.uniform(0.001, 0.999))
        K = (-C) ** (1 / (1 - g)); a = K * mpf(ch["alpha"]); s = K * mpf(ch["sigma"]); ell = mpf(ch["ell"]); p = mpf(ch["p"])
        ok = F.Xs(s, g, rho, eta, tau, C) and F.Gc(a, p, g, rho, eta, tau, C, 16) and F3.Kc_star(s / ell, a, p, g, rho, eta, tau, C, 40) and s / ell < a < 1 / (1 + rho) and ell < 1 / (1 + rho)
        n += 1; fails += (not ok)
        if not ok: print("POINT FAIL", box, ch, float(g), float(rho), float(eta), float(tau), float(C))
print("(2) point tests:", n, "failures:", fails)
# (3) controls
box, ch = boxes[0]
wrong = dict(ch); wrong["alpha"] = ch["alpha"] * 1e3
print("(3) control alpha*1e3 certifies (must be False):", CM.check_box(box, wrong)[0])
wrong = dict(ch); wrong["sigma"] = ch["sigma"] * 1e-3
print("(3) control sigma*1e-3 certifies (must be False):", CM.check_box(box, wrong)[0])
