"""Rasterise the certified boxes (logs/derived/cover_boxes.npz, from extract_cover_boxes.py) onto the 128^4 grid of the finest boxes
of D = [0.1,0.9]^3 x [0.1,0.5] (gamma, rho, eta, tau).  Every box is a union of whole cells.  Cell value = the pass that certified it
(0 = first run, 1..5) or 255 if no box contains it.  adm = admissible fraction of each (rho, eta, tau) cell, {rho > (1-tau) eta},
by a 6 x 6 x 6 midpoint rule.  Checks the uncertified admissible share against logs/cover_volume_r5.log (0.004299).
Output logs/derived/cover_grid.npz.  Not part of any proof."""
import os, re, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); L = os.path.join(HERE, '..', '..', 'logs')
d = np.load(os.path.join(L, 'derived', 'cover_boxes.npz')); lo, hi, pas = d['lo'], d['hi'], d['pas']
o = np.array([.1, .1, .1, .1]); h = np.array([.00625, .00625, .00625, .003125]); N = 128
a = np.rint((lo - o)/h).astype(int); b = np.rint((hi - o)/h).astype(int)
assert np.abs((lo - o)/h - a).max() < 1e-6 and np.abs((hi - o)/h - b).max() < 1e-6 and a.min() >= 0 and b.max() <= N
G = np.full((N, N, N, N), 255, np.uint8); cnt = np.zeros(1, np.int64)
for k in range(len(a)):
    s = G[a[k, 0]:b[k, 0], a[k, 1]:b[k, 1], a[k, 2]:b[k, 2], a[k, 3]:b[k, 3]]
    assert (s == 255).all(), 'overlapping boxes'
    s[...] = pas[k]
m = (np.arange(6) + .5)/6
r = .1 + h[1]*(np.arange(N)[:, None] + m[None, :]); e = .1 + h[2]*(np.arange(N)[:, None] + m[None, :]); t = .1 + h[3]*(np.arange(N)[:, None] + m[None, :])
adm = np.zeros((N, N, N))
for i in range(6):
    for j in range(6):
        for k in range(6):
            adm += (r[:, i][:, None, None] > (1 - t[:, k][None, None, :])*e[:, j][None, :, None])
adm /= 216.
unc = (G == 255).mean(0)                                # share of gamma-cells uncertified, per (rho, eta, tau) cell
share = float((unc*adm).sum()/adm.sum()); ref = float(re.search(r'uncertified ([0-9.]+)', open(os.path.join(L, 'cover_volume_r5.log')).read()).group(1))
print('uncertified admissible share on the grid %.6f (log: %.6f)' % (share, ref))
for p in range(6): print('pass', p, 'admissible share %.4f' % float(((G == p).mean(0)*adm).sum()/adm.sum()))
inad = ((G != 255).any(0) & (adm == 0)).sum(); print('certified cells with zero admissible fraction (any gamma):', int(inad))
np.savez_compressed(os.path.join(L, 'derived', 'cover_grid.npz'), G=G, adm=adm)
