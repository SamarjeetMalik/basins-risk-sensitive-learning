"""Checks a saved certificate without the search code:
 (1) the saved boxes tile the root box exactly: rebuild the bisection tree (a cut at a floating-point midpoint that no box straddles);
 (2) EVERY box is re-proved in mpmath.iv (64 bits) with the formulas of verify_gap.tests (bisecting further if needed, up to 14 cuts).
Run: python -I check_cert.py LEAVES.npz MARGIN NPROC"""
import sys, os, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_gap as G
def tile(lo, hi, L, H):
    st = [(L, H, np.arange(len(lo)))]; nl = 0
    while st:
        L, H, I = st.pop()
        if len(I) == 1 and np.array_equal(lo[I[0]], L) and np.array_equal(hi[I[0]], H): nl += 1; continue
        if len(I) < 2: return None
        for d in range(8):
            m = 0.5*(L[d] + H[d]); a = hi[I, d] <= m; b = lo[I, d] >= m
            if np.all(a ^ b) and a.any() and b.any():
                H1 = H.copy(); H1[d] = m; L2 = L.copy(); L2[d] = m; st += [(L, H1, I[a]), (L2, H, I[b])]; break
        else: return None
    return nl
def work(q):
    lo, hi, code, m = q; G.SPOIL = m
    return [i for i in range(len(lo)) if not G.mp_check(lo[i], hi[i], int(code[i]))]
if __name__ == '__main__':
    f, m, n = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); z = np.load(f); lo, hi, code = z['lo'], z['hi'], z['code']; t = time.time()
    L = np.zeros(8); H = np.array([0.051, .5, 1., 4., 4., 4., 1., 1.])
    assert set(np.unique(code)) <= {2, 4, 5}
    nl = tile(lo, hi, L, H); print(f"boxes {len(lo)} (g>0 {(code==2).sum()}, W>0 {(code==4).sum()}, empty/elsewhere {(code==5).sum()}); tiling exact: {nl == len(lo)}, {time.time()-t:.0f}s", flush=True)
    ch = [(lo[i:i+500], hi[i:i+500], code[i:i+500], m) for i in range(0, len(lo), 500)]
    with Pool(n) as p: bad = sum(len(b) for b in p.imap_unordered(work, ch))
    print(f"margin {m}: mpmath.iv re-proof of all {len(lo)} boxes: {bad} failures, {time.time()-t:.0f}s")
    print("CERTIFICATE", "ACCEPTED" if nl == len(lo) and bad == 0 else "REJECTED")
