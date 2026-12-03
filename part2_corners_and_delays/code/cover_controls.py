"""Deliberate-error controls for the Theorem 9.23 cover (replaces the ad-hoc runs behind logs/cover_controls_r*.log).
For a random sample of certified boxes, perturb the stored choice (alpha x 1e3, sigma x 1e-3, p = 1) and re-run the MPFR
verifier; every perturbed choice must FAIL.  Usage: python cover_controls.py <certified json> [n=200] [seed=1]"""
import json, random, sys
import cover_verify_mpfr_full as F
src = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 200; random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
items = json.load(open(src))["certified"]; sample = random.sample(items, min(n, len(items)))
wrong = {"a": 0, "s": 0, "p": 0}; n64 = 0
for b, ch in sample:
    N, M = int(ch.get("N", 16)), int(ch.get("M", 40)); n64 += N == 64
    for k, mod in (("a", dict(alpha=ch["alpha"] * 1e3)), ("s", dict(sigma=ch["sigma"] * 1e-3)), ("p", dict(p=1.0))):
        c2 = dict(ch); c2.update(mod)
        try: ok = F.check(b, c2, N, M)[0]
        except (AssertionError, ZeroDivisionError, ValueError): ok = False
        wrong[k] += ok
print("controls on", len(sample), "boxes of", src, "wrongly certified:", wrong, "N=64 among them", n64)
