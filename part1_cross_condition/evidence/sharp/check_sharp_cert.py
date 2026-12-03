"""For all 45 saved runs of the sharper margin: (1) the starting box is the expected one and the saved boxes fill it exactly; (2) K random boxes per run are
re-proved with mpmath.iv (64 bits), with up to 14 further cuts.   Run: python -I check_sharp_cert.py K NPROC SEED"""
import sys, os, re, glob, json, time, importlib.util
import numpy as np
from multiprocessing import Pool
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H_, os.path.join(H_, '..', 'margin')]
import cert_sh, cert_lo
from cert_lo import tile
import types
lo23 = types.ModuleType('lo23'); src = open(os.path.join(H_, '..', 'margin', 'cert_lo.py')).read(); assert src.count('0.03125') == 1
exec(compile(src.replace('0.03125', '0.23'), 'cert_lo_023', 'exec'), lo23.__dict__)   # cert_lo with the margin 0.23
MOD = {'sh': cert_sh, 'lo': lo23}
def get(d):
    sp = importlib.util.spec_from_file_location('p_'+d, os.path.join(H_, d, 'parts.py')); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m.parts()
PARTS = {p[2]: p+(d,) for d in ('as_run',) for p in get(d)}
def check(q, dmax=14):
    kind, case, l0, h0, code, w = q; st = [(l0, h0, 0)]
    while st:
        l, h, d = st.pop()
        try: ok = MOD[kind].prove(case, l, h, code)
        except (ValueError, ZeroDivisionError): ok = False
        if ok: continue
        if d >= dmax: return False
        j = int(np.argmax((h-l)/w)); m = 0.5*(l[j]+h[j]); h1 = h.copy(); h1[j] = m; l2 = l.copy(); l2[j] = m; st += [(l, h1, d+1), (l2, h, d+1)]
    return True
def one(a):
    n, K, seed = a; kind, case, _, g, d = PARTS[n]; f = os.path.join(H_, d, 'runs', n); log = open(f+'.log').read()
    m = re.search(r"case (\S+) box lo=(\[.*?\]) hi=(\[.*?\])", log); L, H = np.array(json.loads(m.group(2))), np.array(json.loads(m.group(3)))
    want = [list(map(float, r)) for r in MOD[kind].ROOTS[case]]
    if g: want[0] = list(g)
    assert m.group(1) == case and np.array_equal(L, [r[0] for r in want]) and np.array_equal(H, [r[1] for r in want]), n
    assert 'margin=0.23' in log
    z = np.load(f+'_leaves.npz'); lo, hi, code = z['lo'], z['hi'], z['code']; t = time.time(); nl = tile(lo, hi, L, H); t1 = time.time()-t
    I = np.random.default_rng(seed).choice(len(lo), min(K, len(lo)), replace=False); bad = [int(i) for i in I if not check((kind, case, lo[i], hi[i], int(code[i]), H-L))]
    return f"{n}: {len(lo)} boxes, filling exact {nl == len(lo)} ({t1:.0f}s); re-proved {len(I)-len(bad)}/{len(I)}" + (f"  FAILED {bad[:6]} codes {[int(code[b]) for b in bad[:6]]}" if bad else ''), nl == len(lo), len(lo), len(I), len(bad)
if __name__ == '__main__':
    have = {os.path.basename(f)[:-11] for d in ('as_run',) for f in glob.glob(os.path.join(H_, d, 'runs', '*_leaves.npz'))}
    only = sys.argv[4:]; names = [n for n in PARTS if not only or any(n.startswith(o) for o in only)]
    if not only: assert have == set(PARTS) and len(PARTS) == 45, have ^ set(PARTS)
    # the gamma cuts of each case join up exactly
    for kind, case in sorted({p[:2] for p in PARTS.values()}):
        G = sorted(p[3] for p in PARTS.values() if p[:2] == (kind, case) and p[3]); R = MOD[kind].ROOTS[case][0]
        if kind == 'lo': R = (0.47, 0.5)
        if G: assert G[0][0] == R[0] and G[-1][1] == R[1] and all(a[1] == b[0] for a, b in zip(G, G[1:])), (kind, case)
    out = []
    with Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one, [(n, int(sys.argv[1]), int(sys.argv[3])) for n in names]): out.append(r); print(r[0], flush=True)
    assert len(out) == len(names)
    print(len(out), 'runs; all fillings exact', all(r[1] for r in out), '; boxes', sum(r[2] for r in out), '; re-proved sample', sum(r[3] for r in out), 'failures', sum(r[4] for r in out))
