"""The one lo_N2 box that check_margin_cert.py (seed 41) could not re-prove: exact values, the verifier's bound, and re-proofs with more cuts or precision."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, os.path.join(H, '..', 'low_gamma')]
import numpy as np, mpmath
import cert_lo as K, verify_lo as L, check_margin_cert as Ck
from formulas_low import FGE, M_
z = np.load(os.path.join(H, 'as_run/runs/lo_N2_leaves.npz')); i = 630298; lo, hi, code = z['lo'][i], z['hi'][i], int(z['code'][i]); W = np.array([q[1]-q[0] for q in K.ROOTS['N2']])
print('box lo', lo.tolist(), 'hi', hi.tolist(), 'rel. widths', ((hi-lo)/W).tolist(), 'code', code)
c, ns, _ = L.evaluate('N2', lo[None], hi[None]); print('verifier: code', c, 'lower bound on max(E, G)', ns)
mn = [9, 9]; arg = None; rng = np.random.default_rng(0)
for j in range(40000):
    q = rng.random(5); q = np.where(rng.random(5) < .4, np.round(q), q); p = lo+(hi-lo)*q; g, t, e, w, s = [M_(float(v)) for v in p]
    if w <= 0 or not 0 < s < 1 or e <= 0: continue
    u = (1-s)/e
    if w*s*s+u*u < M_('0.0625') or w > t: continue
    F, G, E, _ = FGE(g, t, e, w, u)
    if F <= 0: print('F <= 0 at', p); continue
    m = max(E, G)
    if m < mn[0]: mn = [m, E, G]; arg = p
print('smallest exact max(E, G) on sampled points with om <= tau, B >= 1/16:', [mpmath.nstr(v, 8) for v in mn], 'at', arg)
for prec in (64, 128):
    K.iv.prec = prec
    for d in (14, 17, 20, 24):
        print('prec', prec, 'max cuts', d, 're-proved', Ck.check(('lo', 'N2', lo, hi, code, W), d), flush=True)
