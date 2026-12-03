"""Admissible-volume share of the certified cover (Theorem 9.22) and the union file.
Admissible set: {rho > (1-tau) eta} inside D = [0.1,0.9]^3 x [0.1,0.5] (gamma, rho, eta, tau).
Usage: python cover_volume.py <out_union.json> <certified json>...   (each input has key 'certified' or 'ok')
Volumes are computed by Gauss-Legendre quadrature over (eta, tau) of the exact rho-length; this is a
reported share, not part of the proof."""
import json, sys
import numpy as np
xg, wg = np.polynomial.legendre.leggauss(40)
def adm_vol(b):
    g0, g1 = b["g"]; r0, r1 = b["rho"]; e0, e1 = b["eta"]; t0, t1 = b["tau"]
    E = (e0 + e1) / 2 + (e1 - e0) / 2 * xg; T = (t0 + t1) / 2 + (t1 - t0) / 2 * xg
    W = np.outer(wg, wg) * (e1 - e0) / 2 * (t1 - t0) / 2
    lo = np.maximum(r0, np.outer(E, 1 - T))
    return (g1 - g0) * float((np.clip(r1 - lo, 0, None) * W).sum())
D = {"g": [0.1, 0.9], "rho": [0.1, 0.9], "eta": [0.1, 0.9], "tau": [0.1, 0.5]}
# D itself: split into 8^4 pieces for accurate quadrature of the kink
tot = 0.0
n = 16
for i in range(n):
    for j in range(n):
        for k in range(n):
            b = {"g": [0.1, 0.9], "rho": [0.1 + 0.8 * i / n, 0.1 + 0.8 * (i + 1) / n],
                 "eta": [0.1 + 0.8 * j / n, 0.1 + 0.8 * (j + 1) / n], "tau": [0.1 + 0.4 * k / n, 0.1 + 0.4 * (k + 1) / n]}
            tot += adm_vol(b)
out = sys.argv[1]; allc = []
for fn in sys.argv[2:]:
    d = json.load(open(fn)); c = d.get("certified", d.get("ok", []))
    v = sum(adm_vol(b) for b, ch in c)
    print(fn, "boxes", len(c), "admissible share %.4f" % (v / tot))
    allc += c
v = sum(adm_vol(b) for b, ch in allc)
print("UNION boxes", len(allc), "admissible share %.6f" % (v / tot), "uncertified %.6f" % (1 - v / tot))
json.dump({"certified": allc}, open(out, "w"))
