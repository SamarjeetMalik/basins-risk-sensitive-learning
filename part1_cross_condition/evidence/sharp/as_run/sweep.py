import sys, os, hashlib, json, subprocess, time, platform
from concurrent.futures import ThreadPoolExecutor
import numpy, mpmath
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from parts import parts
S = [l.split() for l in open(os.path.join(H, 'SHA256SUMS'))]
def run(q):
    kind, case, name, g = q
    for h, f in S: assert hashlib.sha256(open(os.path.join(H, f), 'rb').read()).hexdigest() == h, f
    t = time.time(); cmd = [sys.executable, '-I', '-B', os.path.join(H, 'sharp', f'verify_{kind}.py'), case, name, os.path.join(H, 'runs'), '--maxboxes', '1500000000', '--save', '--margin', '0.23']
    if g: cmd += ['--g', repr(g[0]), repr(g[1])]
    r = subprocess.run(cmd, capture_output=True, text=True); ok = r.returncode == 0 and f'{kind.upper()} VERDICT CERTIFIED: open boxes 0' in r.stdout
    print(json.dumps(dict(name=name, kind=kind, case=case, g=g, ok=ok, sec=round(time.time()-t, 1), err=r.stderr[-200:])), flush=True); return ok
P = parts(); assert len(P) == 11 + 26 + 8 == len({p[2] for p in P}); t0 = time.time()
print('started', time.strftime('%F %T'), 'python', platform.python_version(), 'numpy', numpy.__version__, 'mpmath', mpmath.__version__, platform.platform(), 'workers', sys.argv[1], flush=True)
P.sort(key=lambda p: (p[1][0] != 'H', p[1][0] != 'B', p[3] or (0, 0)))
with ThreadPoolExecutor(int(sys.argv[1])) as ex: res = list(ex.map(run, P))
print(len(res), 'runs, certified', sum(res), 'elapsed h %.2f' % ((time.time()-t0)/3600))
