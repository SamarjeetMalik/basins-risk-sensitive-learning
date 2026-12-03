"""Negative controls: tampered layouts, wrong labels, and false claims that must NOT certify (a margin above the proved upper bound 0.2336; UQ with
a multiplier for which the search had found negative minima)."""
import sys, os, subprocess, re, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import check_sharp_cert as K
rng = np.random.default_rng(0)
for n in ('sh_UQ', 'sh_P1', 'sh_Q1', 'sh_L1'):
    kind, case, _, g, d = K.PARTS[n]; z = np.load(os.path.join(H, d, 'runs', n+'_leaves.npz')); lo, hi, code = z['lo'], z['hi'], z['code']; R = np.array(K.MOD[kind].ROOTS[case], float); j = min(777, len(lo)-1)
    m = np.arange(len(lo)) != j; h2 = hi.copy(); h2[j, 4] = .5*(lo[j, 4]+hi[j, 4])
    print(n, 'untouched accepted', K.tile(lo, hi, R[:, 0], R[:, 1]) == len(lo), '; one deleted accepted', K.tile(lo[m], hi[m], R[:, 0], R[:, 1]) == m.sum(), '; one shrunk accepted', K.tile(lo, h2, R[:, 0], R[:, 1]) == len(lo))
    for a in (2, 3, 4):
        I = np.where(code == a)[0]
        if len(I) == 0: continue
        I = rng.choice(I, min(200, len(I)), replace=False); print('  ', len(I), f'boxes with label {a} relabelled 5: re-proved', sum(K.check((kind, case, lo[i], hi[i], 5, R[:, 1]-R[:, 0]), 3) for i in I), flush=True)
P = os.path.join(H, 'controls'); os.makedirs(os.path.join(P, 'sharp'), exist_ok=True); os.makedirs(os.path.join(P, 'cap'), exist_ok=True)
for f in os.listdir(os.path.join(H, 'as_run', 'cap')):
    if f.endswith('.py'): open(os.path.join(P, 'cap', f), 'w').write(open(os.path.join(H, 'as_run', 'cap', f)).read())
s = open(os.path.join(H, 'as_run/sharp/verify_sh.py')).read()
# UQ for psi = f' itself (multiplier 1): drop the factor q^(1+k) and use each term's own power
for a, b in (("Ta = jm(jratio(q, a, 1 + k), na); Tb = jm(jratio(q, b, 1 + k), nb)", "one_ = (o1, o0, o0); Ta = jm(jratio(one_, a, 1 + k), na); Tb = jm(jratio(one_, b, 1 + k), nb); nq = jm(jratio(one_, q, 1 + k), nq)"),):
    assert s.count(a) == 1; s = s.replace(a, b)
open(os.path.join(P, 'sharp/verify_sh_mult1.py'), 'w').write(s)
run = lambda a: subprocess.run([sys.executable, '-I', '-B']+a, capture_output=True, text=True)
for name, a in (('UQ with multiplier 1 (negative minima exist)', [P+'/sharp/verify_sh_mult1.py', 'UQ', 'uq_mult1', P, '--maxboxes', '15000000']),
                ('H1 near the smallest point, margin 0.2336 (false by Proposition prop:upper)', [H+'/as_run/sharp/verify_sh.py', 'H1', 'h1_02336', P, '--g', '0.0', '0.01', '--t', '0.49', '0.5', '--margin', '0.2336', '--maxboxes', '40000000'])):
    q = run(a); print(name, '->', re.findall(r'VERDICT.*', q.stdout), re.findall(r'evaluations, depth \d+', q.stdout), re.findall(r'hull of open.*', q.stdout), q.stderr[-200:], flush=True)
