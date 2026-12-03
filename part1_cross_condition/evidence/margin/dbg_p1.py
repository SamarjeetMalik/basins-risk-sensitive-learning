"""The two co_P1 boxes that check_margin_cert.py (seed 41) could not re-prove."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np
import cert_co as K, verify_co as L, check_margin_cert as Ck
from formulas_co import C, M_, mp, Gco
z = np.load(os.path.join(H, 'as_run_co/runs/co_P1_leaves.npz')); R = np.array(K.ROOTS['P1'], float); W = R[:, 1]-R[:, 0]; rng = np.random.default_rng(0)
for i in (6, 3):
    lo, hi, code = z['lo'][i], z['hi'][i], int(z['code'][i]); print('box', i, lo.tolist(), hi.tolist(), 'code', code)
    c, ns, X = L.evaluate('P1', lo[None], hi[None]); print('  verifier: code', c, 'G bound', ns, 'bound on Y - M sup l^2k:', X)
    mn = M_(9e9); arg = None; n = 0
    for j in range(20000):
        q = rng.random(7); q = np.where(rng.random(7) < .4, np.round(q), q); p = lo+(hi-lo)*q; g, t, e, l, zz, pp, cc = [M_(float(v)) for v in p]
        if l <= 0 or l*zz >= 1 or t*e*e > 1 or e*l > 1 or l*l*(1-t*e*e) > M_(1)/29: continue
        A, B_ = l*(zz+(4-zz)*pp), l*zz*cc
        if A >= 1 or l*l*(1-A)*(1-B_)+A*B_ == 0: continue
        v = C.Xab(g, t, e*l, l*l, M_(0), 1-l*zz, A, B_); n += 1
        if v < mn: mn = v; arg = p
    print('  smallest exact X/(S gamma), C term dropped, at', n, 'sampled points:', mp.nstr(mn, 8), 'at', arg)
    for d in (14, 16, 18, 20, 22): print('  max cuts', d, 're-proved', Ck.check(('co', 'P1', lo, hi, code, W), d), flush=True)
