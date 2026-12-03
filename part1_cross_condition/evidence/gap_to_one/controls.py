"""Negative controls for check_cert.py: tampered certificates must be rejected."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, 'as_run', 'gap_to_one'))
import check_cert as K
G = K.G; z = np.load(os.path.join(H, 'as_run/runs/cert_m0_leaves.npz')); lo, hi, code = z['lo'], z['hi'], z['code']
L = np.zeros(8); R = np.array([0.051, .5, 1., 4., 4., 4., 1., 1.]); rng = np.random.default_rng(1)
print("untouched: tiling", K.tile(lo, hi, L, R) == len(lo))
i = int(rng.integers(len(lo))); m = np.arange(len(lo)) != i
print("one box deleted: tiling accepted?", K.tile(lo[m], hi[m], L, R) == m.sum())
h2 = hi.copy(); j = int(rng.integers(8)); h2[i, j] = 0.5*(lo[i, j] + hi[i, j]); print("one box shrunk: tiling accepted?", K.tile(lo, h2, L, R) == len(lo))
I = rng.choice(np.where(code == 4)[0], 2000, replace=False)
for mg in (0.0, 0.25, 1.0):
    G.SPOIL = mg; print(f"2000 random W boxes of cert_m0, margin {mg}, at most 4 cuts: failures", sum(not G.mp_check(lo[q], hi[q], 4, 4) for q in I))
G.SPOIL = 0.0
J = rng.choice(np.where(code == 4)[0], 2000, replace=False); print("2000 W boxes relabelled g>0, at most 4 cuts: failures", sum(not G.mp_check(lo[q], hi[q], 2, 4) for q in J))
J = rng.choice(np.where(code != 5)[0], 2000, replace=False); print("2000 real boxes relabelled empty, at most 4 cuts: failures", sum(not G.mp_check(lo[q], hi[q], 5, 4) for q in J))
