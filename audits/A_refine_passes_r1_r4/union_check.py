"""Step 3: union geometry (inside D, dyadic alignment, duplicates, overlaps) and an independent volume share."""
import numpy as np, json, time, mpmath as mp
OUT = "./"
Z = np.load(OUT + "union_arrays.npz"); A = Z["A"]; pid = Z["pid"]
n = len(A); print("boxes", n)
lo = A[:, [0, 2, 4, 6]]; hi = A[:, [1, 3, 5, 7]]
Dlo = np.array([0.1, 0.1, 0.1, 0.1]); Dhi = np.array([0.9, 0.9, 0.9, 0.5])
print("all lo<hi:", bool((lo < hi).all()))
print("inside D (float, inclusive):", bool((lo >= Dlo - 0).all() and (hi <= Dhi).all()),
      " min lo", lo.min(0), " max hi", hi.max(0))
K = 24; S = 2.0 ** K
cell = np.array([0.1, 0.1, 0.1, 0.1])
IL = (lo - Dlo) / cell * S; IH = (hi - Dlo) / cell * S
ILr = np.rint(IL).astype(np.int64); IHr = np.rint(IH).astype(np.int64)
print("max |float->dyadic| error in units of 2^-%d cell:" % K, float(max(abs(IL - ILr).max(), abs(IH - IHr).max())))
Lg = IHr - ILr
pow2 = (Lg & (Lg - 1)) == 0
print("all lengths powers of two:", bool(pow2.all()), " aligned (lo % len == 0):", bool(((ILr % Lg) == 0).all()))
# float consistency: each integer coordinate value should map to one float value per dimension
for d in range(4):
    vals = {}
    bad = 0
    for iv, fv in zip(np.concatenate([ILr[:, d], IHr[:, d]]), np.concatenate([lo[:, d], hi[:, d]])):
        if iv in vals and vals[iv] != fv: bad += 1
        vals.setdefault(iv, fv)
    print("dim", d, "distinct grid values", len(vals), "integer coords with >1 float representation:", bad)
# duplicates
keys = np.concatenate([ILr, IHr], axis=1)
u = np.unique(keys, axis=0); print("duplicate boxes:", n - len(u))
# overlaps: root cell index (each box must be inside one root cell of the 8x8x8x4 grid)
root = ILr // int(S); rootH = (IHr - 1) // int(S)
print("every box inside a single root cell:", bool((root == rootH).all()))
rid = ((root[:, 0] * 8 + root[:, 1]) * 8 + root[:, 2]) * 4 + root[:, 3]
order = np.argsort(rid, kind="stable"); rs = rid[order]
starts = np.flatnonzero(np.r_[True, rs[1:] != rs[:-1]]); ends = np.r_[starts[1:], len(rs)]
t0 = time.time(); overl = 0; maxg = 0
for s, e in zip(starts, ends):
    idx = order[s:e]; m = len(idx); maxg = max(maxg, m)
    a, b = ILr[idx], IHr[idx]
    for c0 in range(0, m, 2000):
        A1, B1 = a[c0:c0 + 2000, None, :], b[c0:c0 + 2000, None, :]
        ov = ((A1 < b[None]) & (a[None] < B1)).all(axis=2)
        k = np.arange(c0, min(m, c0 + 2000))
        ov[np.arange(len(k)), k] = False
        overl += int(ov.sum())
print("overlapping ordered pairs (interiors):", overl, " largest root group", maxg, "%.0fs" % (time.time() - t0))
# ---- volume: exact admissible volume of D, and of the union (closed form in eta, GL in tau)
def inner(r0, r1, e0, e1, c):
    # int_{e0}^{e1} clip(r1 - max(r0, c*eta), 0, r1-r0) d eta, exact piecewise-linear integral
    a = np.clip(r0 / c, e0, e1); b = np.clip(r1 / c, e0, e1)
    v = (r1 - r0) * (a - e0)
    v = v + r1 * (b - a) - c * (b * b - a * a) / 2
    return v
xg, wg = np.polynomial.legendre.leggauss(24)
def box_adm(r0, r1, e0, e1, t0_, t1_):
    T = (t0_[:, None] + t1_[:, None]) / 2 + (t1_ - t0_)[:, None] / 2 * xg[None]
    C = 1 - T
    V = inner(r0[:, None], r1[:, None], e0[:, None], e1[:, None], C)
    return (V * wg[None]).sum(1) * (t1_ - t0_) / 2
vb = (hi[:, 0] - lo[:, 0]) * box_adm(lo[:, 1], hi[:, 1], lo[:, 2], hi[:, 2], lo[:, 3], hi[:, 3])
# D's admissible volume, high-precision quadrature with breakpoints
mp.mp.dps = 30
def Lrho(eta, tau):
    return max(mp.mpf(0), mp.mpf("0.9") - max(mp.mpf("0.1"), (1 - tau) * eta))
def f_tau(tau):
    c = 1 - tau; bps = sorted(set([mp.mpf("0.1"), mp.mpf("0.9"), min(max(mp.mpf("0.1") / c, mp.mpf("0.1")), mp.mpf("0.9")), min(max(mp.mpf("0.9") / c, mp.mpf("0.1")), mp.mpf("0.9"))]))
    return mp.quad(lambda e: Lrho(e, tau), bps)
VD = mp.mpf("0.8") * mp.quad(f_tau, [mp.mpf("0.1"), mp.mpf(1) / 9, mp.mpf("0.5")])
print("admissible volume of D:", mp.nstr(VD, 15), " total volume of D", 0.8 ** 3 * 0.4)
share = vb.sum() / float(VD)
print("union admissible volume %.10f  share %.6f" % (vb.sum(), share))
for k, nm in enumerate(["main", "r1", "r2", "r3", "r4"]):
    print("  pass", nm, "boxes", int((pid == k).sum()), "share %.6f" % (vb[pid == k].sum() / float(VD)))
print("boxes with zero admissible volume:", int((vb <= 0).sum()))
# ---- Monte Carlo membership (independent of quadrature)
rng = np.random.default_rng(20261203)
NMC = 2_000_000
P = Dlo + (Dhi - Dlo) * rng.random((NMC, 4))
adm = P[:, 1] > (1 - P[:, 3]) * P[:, 2]
Pa = P[adm]
# locate: integer coordinate of point, root cell, then test boxes of that root
IP = (Pa - Dlo) / cell * S
rp = np.floor(IP / S).astype(np.int64)
ridp = ((rp[:, 0] * 8 + rp[:, 1]) * 8 + rp[:, 2]) * 4 + rp[:, 3]
inside = np.zeros(len(Pa), bool)
grp = {int(rs[s]): order[s:e] for s, e in zip(starts, ends)}
o2 = np.argsort(ridp)
rps = ridp[o2]; st2 = np.flatnonzero(np.r_[True, rps[1:] != rps[:-1]]); en2 = np.r_[st2[1:], len(rps)]
for s, e in zip(st2, en2):
    r = int(rps[s]); pts = o2[s:e]
    if r not in grp: continue
    bi = grp[r]
    for c0 in range(0, len(pts), 512):
        pp = Pa[pts[c0:c0 + 512]]
        inn = ((lo[bi][None] <= pp[:, None, :]) & (pp[:, None, :] <= hi[bi][None])).all(2).any(1)
        inside[pts[c0:c0 + 512]] = inn
na = len(Pa); k = int(inside.sum()); ph = k / na
se = (ph * (1 - ph) / na) ** 0.5
print("MC: admissible points", na, "in union", k, "share %.5f  95%% CI [%.5f, %.5f]" % (ph, ph - 1.96 * se, ph + 1.96 * se))
print("MC admissible fraction of D %.5f (quadrature %.5f)" % (na / NMC, float(VD) / (0.8 ** 3 * 0.4)))
