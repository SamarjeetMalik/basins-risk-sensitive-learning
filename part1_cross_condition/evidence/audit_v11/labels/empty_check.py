"""The boxes of the label-5 control that relabel accepts: do they contain any valid point?  Same sample as relabel.py (seed 5); each box accepted alone by relabel is sampled at 400,000 points + all corners."""
import numpy as np, subprocess, itertools
M = '/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/'; B = '/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/ind/relabel'
for f, kind, case in ((M+'as_run_co/runs/co_P1_leaves.npz', 'co', 'P1'), (M+'as_run/runs/hi_K_leaves.npz', 'hi', 'K')):
    z = np.load(f); lo, hi, code = z['lo'], z['hi'], z['code']; r = np.random.default_rng(5); i = r.choice(len(lo), min(len(lo), 400), replace=False); lo, hi, code = lo[i], hi[i], code[i]; i = code != 5; lo, hi, code = lo[i], hi[i], code[i]; n = 0; tot = 0; lab = []
    for L, H, c in zip(lo, hi, code):
        q = subprocess.run([B, kind, case, '1'], input=np.array([1, len(L)], np.int64).tobytes()+L.tobytes()+H.tobytes()+bytes([5]), capture_output=True).stdout.decode()
        if not q.strip().endswith('FAILED 0'): continue
        n += 1; lab.append(int(c)); P = np.concatenate([L+(H-L)*r.random((400000, len(L))), L+(H-L)*np.array(list(itertools.product((0, 1), repeat=len(L))))])
        if case == 'P1': g, t, e, l, zz, p, _ = P.T; v = (t*e*e <= 1) & (e*l <= 1) & (l*l*(1-t*e*e) < 1/29) & (l*zz < 1) & (l*(zz+(4-zz)*p) < 1)
        else: g, eta, b, h = P.T; u = b*h; s = 1-eta*u; om = b*b*(1-h*h)/s**2; v = (om <= (1-g)/4) & (u <= (1-g)/4)
        tot += int(v.sum())
    print(case, 'boxes accepted as "no valid point":', n, 'original labels', lab, '; valid points found in them by sampling:', tot)
