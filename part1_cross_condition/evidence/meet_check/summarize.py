"""Totals the meet() counts of an instrumented rerun and checks each new box file against BOX_FILES_SHA256.txt.
Run:  python3 -I -B summarize.py COPY   where COPY holds margin/as_run and sharp/as_run after the two sweeps (see README.md).
Works without the saved box files: it compares hashes, not files."""
import json, os, glob, hashlib, sys
C = os.path.abspath(sys.argv[1]); R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
H = {n.strip(): d for d, n in (l.split('  ', 1) for l in open(os.path.join(R, 'BOX_FILES_SHA256.txt')))}
def sha(p):
    x = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 22), b''): x.update(b)
    return x.hexdigest()
for p in ('margin', 'sharp'):
    runs = [json.loads(l) for l in open(os.path.join(C, p, 'as_run', 'sweep.out')) if l.startswith('{')]
    cnt = {os.path.basename(f)[:-5]: json.load(open(f)) for f in glob.glob(os.path.join(C, p, 'as_run', 'meet_counts', '*.json'))}
    tot = {k: sum(c[k] for c in cnt.values()) for k in ('calls', 'elems', 'empty', 'nan')}
    same = [r['name'] for r in runs if sha(os.path.join(C, p, 'as_run', 'runs', r['name'] + '_leaves.npz')) == H.get('evidence/%s/as_run/runs/%s_leaves.npz' % (p, r['name']))]
    print(f"{p}: {len(runs)} runs, certified {sum(r['ok'] for r in runs)}; meet() used in {len(cnt)} runs: {tot}; max gap {max([c['max_gap'] for c in cnt.values()] or [0])}")
    print(f"   box files matching BOX_FILES_SHA256.txt: {len(same)} of {len(runs)}")
    print('   runs with empty or NaN:', [n for n, c in cnt.items() if c['empty'] or c['nan']])
