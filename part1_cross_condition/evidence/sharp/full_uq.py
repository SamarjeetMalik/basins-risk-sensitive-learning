"""Re-proves EVERY saved UQ box (and SR, SZ, T2) with check_sharp_cert's method (at most 14 further cuts each)."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, check_sharp_cert as K, cert_sh
from multiprocessing import Pool
def job(a):
    case, l, h, c, w = a; cert_sh.STAT.clear(); bad = [i for i in range(len(l)) if not K.check(('sh', case, l[i], h[i], int(c[i]), w))]; return len(l), len(bad), dict(cert_sh.STAT)
if __name__ == '__main__':
    with Pool(8) as P:
        for case in ('SR', 'SZ', 'T2', 'UQ'):
            z = np.load(f'as_run/runs/sh_{case}_leaves.npz'); lo, hi, co = z['lo'], z['hi'], z['code']; R = np.array(cert_sh.ROOTS[case], float); W = R[:, 1]-R[:, 0]; n = b = 0; st = collections.Counter()
            for x, y, s in P.imap_unordered(job, [(case, lo[i:i+500], hi[i:i+500], co[i:i+500], W) for i in range(0, len(lo), 500)]): n += x; b += y; st.update(s)
            print(case, 'boxes', len(lo), 'checked', n, 'not re-proved', b, 'labels', np.bincount(co).tolist(), 'pieces proved by formula', dict(st), flush=True)
