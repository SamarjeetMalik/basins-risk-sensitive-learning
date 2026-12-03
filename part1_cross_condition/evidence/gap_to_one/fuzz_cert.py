"""Random points of random certified boxes of cert_m025 (near kappa = 0 too): the certified statement is checked at 60 digits.
p is not free: om is recomputed from om = kappa p/(1-p) if that lies in the box, otherwise kappa from om (points off the surface are skipped)."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas import *
z = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'as_run/runs/cert_m025_leaves.npz')); lo, hi, code = z['lo'], z['hi'], z['code']
rng = np.random.default_rng(8); n = {2: 0, 4: 0, 5: 0}; bad = {2: 0, 4: 0, 5: 0}; skip = 0; mW = M(99)
I = np.concatenate([rng.choice(np.where(code == c)[0], s) for c, s in ((2, 60000), (4, 120000), (5, 60000))])
for i in I:
    P = lo[i] + rng.random(8)*(hi[i]-lo[i]); k, tau, eta, om, u, ep, v, p = [M(float(t)) for t in P]
    o2 = k*p/(1-p) if p < 1 else M(99)
    if lo[i, 3] <= o2 <= hi[i, 3] and o2 > 0: om = o2
    else:
        k2 = om*(1-p)/p if p > 0 else M(99)
        if not (lo[i, 0] <= k2 <= hi[i, 0] and k2 > 0): skip += 1; continue
        k = k2
    if k <= 0 or eta <= 0 or om <= 0: skip += 1; continue
    c = int(code[i]); n[c] += 1
    if c == 5:
        bad[5] += not ((om <= .25 and u <= .25) or om+u+ep >= 4); continue
    if (om <= .25 and u <= .25) or om+u+ep >= 4 or u <= 0: n[c] -= 1; skip += 1; continue
    qm = u*ep if ep <= u else (u+ep)**2/4; q = v*qm; S = u+ep; r = mp.sqrt(max(S*S/4-q, 0))
    for a, b in ((S/2+r, S/2-r), (S/2-r, S/2+r)):
        f, g, xi = fgx(k, tau, eta, om, u, a, b)
        if f <= 0: break
        if c == 2: bad[2] += not g > 0
        else: bad[4] += not (xi+g)/k > .25; mW = min(mW, (xi+g)/k)
print("points compared", n, "violations", bad, "skipped (not on om = kappa p/(1-p), or outside the region)", skip, "; smallest W/kappa in W boxes", mp.nstr(mW, 6))
