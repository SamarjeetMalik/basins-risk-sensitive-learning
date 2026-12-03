"""Exact filling check, own method.  Every box must be a dyadic-bisection box: we rebuild the k-d tree by recursion on arrays.
At a node with box [L,H] (floats, midpoint m = 0.5*(l+h) as the search uses): if there is one leaf it must equal [L,H] exactly; otherwise some dimension j
must split the set cleanly at m (every leaf entirely on one side, both sides non-empty).  If several j work, any is fine: a clean cut of the node's leaves
into two closed halves preserves 'the leaves fill the node iff each group fills its half'.  Interval ends compared exactly."""
import numpy as np, glob, os, sys, re, json
M = '/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/'
files = [M+'as_run/runs/'+f for f in sorted(os.listdir(M+'as_run/runs')) if f.endswith('.npz')]+[M+'as_run_co/runs/'+f for f in sorted(os.listdir(M+'as_run_co/runs')) if f.endswith('.npz')]
sel = int(sys.argv[1]); mod = int(sys.argv[2]); bad = 0
for q, f in enumerate(files):
    if q % mod != sel: continue
    z = np.load(f); lo, hi = z['lo'], z['hi']; D = lo.shape[1]; n = len(lo)
    log = open(f.replace('_leaves.npz', '.log')).read(); l0 = np.array(json.loads(re.search(r'lo=(\[.*?\])', log).group(1))); h0 = np.array(json.loads(re.search(r'hi=(\[.*?\])', log).group(1)))
    assert lo.dtype == hi.dtype == np.float64 and (lo < hi).all()
    idx = np.arange(n); st = [(l0, h0, 0, n, 0)]; ok = True; deep = 0
    while st:
        L, H, a, b, dp = st.pop(); deep = max(deep, dp)
        ids = idx[a:b]
        if b-a == 1:
            i = ids[0]
            if not ((lo[i] == L).all() and (hi[i] == H).all()): ok = False; print('MISMATCH', f, L, H, lo[i], hi[i]); break
            continue
        if b == a: ok = False; print('EMPTY NODE', f, L, H); break
        done = False
        lo_, hi_ = lo[ids], hi[ids]
        for j in range(D):
            m = 0.5*(L[j]+H[j])
            left = hi_[:, j] <= m
            c = int(left.sum())
            if 0 < c < b-a and (left | (lo_[:, j] >= m)).all():
                idx[a:b] = np.concatenate([ids[left], ids[~left]])
                h1 = H.copy(); h1[j] = m; l2 = L.copy(); l2[j] = m
                st.append((L, h1, a, a+c, dp+1)); st.append((l2, H, a+c, b, dp+1)); done = True; break
        if not done: ok = False; print('NO CLEAN CUT', f, L, H, b-a); break
    bad += not ok
    print(os.path.basename(f), n, 'fills', ok, 'depth', deep, 'root', l0.tolist(), h0.tolist(), 'codes', np.bincount(z['code'], minlength=7).tolist(), flush=True)
print('bad', bad)
