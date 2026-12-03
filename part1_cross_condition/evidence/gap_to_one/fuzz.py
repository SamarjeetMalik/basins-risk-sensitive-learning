"""verify_gap's lower bounds for g and W/kappa against 60-digit values (formulas.py) at a random point of random boxes.
Points are mapped exactly as the box coordinates say (v = q/qm, p = om/(om+kappa)); a box is built AROUND the point, so it is never empty."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_gap as G
from formulas import *
rng = np.random.default_rng(5); N = 120000; n = 0; P = []; T = []
R = np.array([.051, .5, 1, 4, 4, 4, 1, 1.])
while len(P) < N:
    k = .051*10**(-rng.random()*rng.choice([.1, 1, 8])); tau = rng.choice([.5, .5*rng.random(), .5-10**(-1-6*rng.random())]); eta = rng.choice([1., rng.random(), 10**(-6*rng.random())])
    om = rng.choice([4*rng.random(), k*10**(-4+8*rng.random()), 10**(-9*rng.random())]); u = rng.choice([4*rng.random(), .25+rng.random(), 10**(-6*rng.random())])
    if om <= .25 and u <= .25: continue
    ep = rng.choice([0., 4*rng.random(), u*rng.random(), u, 10**(-8*rng.random())])
    if om+u+ep > 4: continue
    v = rng.choice([0., 1., rng.random()]); P.append([k, tau, eta, om, u, ep, v, om/(om+k)])
P = np.array(P); w = R*10**(-7*rng.random((N, 1)))*rng.random((N, 8))*rng.choice([0., 1.], (N, 8), p=[.2, .8]); f = rng.random((N, 8))
lo = np.maximum(P - f*w, 0); hi = np.minimum(P + (1-f)*w, R); lo[:, 7] = np.maximum(lo[:, 7] - 1e-15, 0); hi[:, 7] = np.minimum(hi[:, 7] + 1e-15, 1)
code, W, g = G.evaluate(lo, hi); bad = dict(g=0, W=0, empty=0); cnt = dict(g=0, W=0, skipped_f=0); tight = []
for i in range(N):
    k, tau, eta, om, u, ep, v = [M(float(z)) for z in P[i, :7]]
    qm = u*ep if ep <= u else (u+ep)**2/4; q = v*qm; S = u+ep; r = mp.sqrt(max(S*S/4-q, 0)); al, be = S/2+r, S/2-r
    if code[i] == 5: bad['empty'] += 1; print('EMPTY', P[i].tolist(), lo[i].tolist(), hi[i].tolist()); continue
    ff = None; mn = mp.inf
    for a, b in ((al, be), (be, al)):
        ff, gg, xi = fgx(k, tau, eta, om, u, a, b); mn = min(mn, (xi+gg)/k)
    if ff <= 0: cnt['skipped_f'] += 1; continue
    if g[i] > -1e299:
        cnt['g'] += 1; bad['g'] += not M(float(g[i])) <= gg
    if W[i] > -1e299:
        cnt['W'] += 1; bad['W'] += not M(float(W[i])) <= mn
        if w[i].max() < 1e-5: tight.append(float(mn - M(float(W[i]))))
print(N, "boxes; compared", cnt, "violations", bad, "; codes", np.bincount(code, minlength=6).tolist(), "; median slack of W/kappa on small boxes %.3g" % np.median(tight))
