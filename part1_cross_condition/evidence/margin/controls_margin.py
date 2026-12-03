"""Negative controls.  (a) Layouts with one box deleted or shrunk must be rejected.  (b) Wrong labels.  (c) Margins that are too large must NOT certify,
with a budget several times what the true margin needed, and (for lo) an explicit saddle point below the false margin."""
import sys, os, subprocess, re, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import check_margin_cert as K
rng = np.random.default_rng(0)
for n in ('hi_C1', 'lo_C1', 'co_P1'):
    kind, case, _, g, d = K.PARTS[n]; z = np.load(os.path.join(H, d, 'runs', n+'_leaves.npz')); lo, hi, code = z['lo'], z['hi'], z['code']; R = np.array(K.MOD[kind].ROOTS[case], float)
    m = np.arange(len(lo)) != 777; h2 = hi.copy(); h2[777, 4] = .5*(lo[777, 4]+hi[777, 4])
    print(n, 'untouched accepted', K.tile(lo, hi, R[:, 0], R[:, 1]) == len(lo), '; one deleted accepted', K.tile(lo[m], hi[m], R[:, 0], R[:, 1]) == m.sum(), '; one shrunk accepted', K.tile(lo, h2, R[:, 0], R[:, 1]) == len(lo))
    for a, b in ((2, 5), (4, 5), (2, 4), (4, 2)):
        I = np.where(code == a)[0]; I = rng.choice(I, min(200, len(I)), replace=False); print('  ', len(I), f'boxes with label {a} relabelled {b}: re-proved', sum(K.check((kind, case, lo[i], hi[i], b, R[:, 1]-R[:, 0]), 3) for i in I), flush=True)
P = os.path.join(H, 'controls'); os.makedirs(os.path.join(P, 'margin'), exist_ok=True); os.makedirs(os.path.join(P, 'cap'), exist_ok=True)
for f in os.listdir(os.path.join(H, 'as_run', 'cap')):
    if f.endswith('.py'): open(os.path.join(P, 'cap', f), 'w').write(open(os.path.join(H, 'as_run', 'cap', f)).read())
s = open(os.path.join(H, 'as_run/margin/verify_hi.py')).read(); a = "km = up(up(1 - g.lo)*0.25)"; assert s.count(a) == 1
open(os.path.join(P, 'margin/verify_hi_false.py'), 'w').write(s.replace(a, "km = up(up(1 - g.lo)*0.9)"))
def run(args): return subprocess.run([sys.executable, '-I', '-B']+args, capture_output=True, text=True).stdout
for name, args in (('hi B1 [0.935,0.95] with margin 0.9 kappa (smallest found: 0.69-0.73 kappa)', [P+'/margin/verify_hi_false.py', 'B1', 'false_hi', P, '--g', '0.935', '0.95', '--maxboxes', '80000000']),
                   ('lo B1 [0.12,0.15] with margin 0.05 (limit value at 0.12: 0.0419)', [H+'/as_run/margin/verify_lo.py', 'B1', 'false_lo', P, '--g', '0.12', '0.15', '--margin', '0.05', '--maxboxes', '30000000']),
                   ('co P1 with margin 1.0', [H+'/as_run_co/margin/verify_co.py', 'P1', 'false_co', P, '--margin', '1.0', '--maxboxes', '5000000'])):
    o = run(args); print(name, '->', re.findall(r'VERDICT.*', o), re.findall(r'hull of open.*', o), flush=True)
