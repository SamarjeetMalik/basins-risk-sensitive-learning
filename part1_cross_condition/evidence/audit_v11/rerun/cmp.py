import numpy as np, glob, os
M = '/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/'; O = os.path.dirname(os.path.abspath(__file__))+'/out/'
tot = 0
for f in sorted(glob.glob(O+'*.npz')):
    n = os.path.basename(f); g = M+('as_run_co/runs/' if n.startswith('co') else 'as_run/runs/')+n
    a, b = np.load(f), np.load(g); same = all(a[k].tobytes() == b[k].tobytes() and a[k].dtype == b[k].dtype for k in ('lo', 'hi', 'code'))
    fb = open(f, 'rb').read() == open(g, 'rb').read(); tot += len(a['code']); print(n, 'boxes', len(a['code']), 'arrays identical', same, 'file identical', fb)
print('total boxes', tot)
