import numpy as np, os, sys, subprocess, re, time
H = os.path.dirname(os.path.abspath(__file__)); M = '/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/'
pat = re.compile(sys.argv[1]); nt = sys.argv[2]; corrupt = sys.argv[3] if len(sys.argv) > 3 else None
fs = [(d+f) for d in (M+'as_run_co/runs/', M+'as_run/runs/') for f in sorted(os.listdir(d)) if f.endswith('.npz') and pat.search(f)]
tot = 0; fail = 0
for f in fs:
    z = np.load(f); lo, hi, code = z['lo'], z['hi'], z['code']; nm = os.path.basename(f)[:-11]; kind, case = nm.split('_')[:2]
    if corrupt: # negative controls: relabel a random sample
        r = np.random.default_rng(5); i = r.choice(len(lo), min(len(lo), 400), replace=False); lo, hi, code = lo[i], hi[i], code[i]; i = code != int(corrupt); lo, hi, code = lo[i], hi[i], np.full(i.sum(), int(corrupt), np.int8)
    t = time.time(); p = subprocess.Popen([H+'/relabel', kind, case, nt], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    p.stdin.write(np.array(lo.shape, np.int64).tobytes()); p.stdin.write(np.ascontiguousarray(lo).tobytes()); p.stdin.write(np.ascontiguousarray(hi).tobytes()); p.stdin.write(code.astype(np.int8).tobytes()); p.stdin.close()
    out = p.stdout.read().decode(); p.wait(); L = out.strip().split('\n'); tot += len(code); fail += sum(l.startswith('FAILED') for l in L)
    print(nm, L[-1], f'{time.time()-t:.1f}s', flush=True)
    if not corrupt:
        for l in L[:-1][:5]: print('   ', l)
print('files', len(fs), 'boxes', tot, 'FAILED', fail)
