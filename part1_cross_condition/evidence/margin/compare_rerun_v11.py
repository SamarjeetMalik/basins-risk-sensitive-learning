"""Compares our rerun of the audit's prover (rerun_v11/out) with the audit's output (audit_v11/ind/out2): everything except run times."""
import re, os
H = os.path.dirname(os.path.abspath(__file__)); A, B = os.path.join(H, 'rerun_v11', 'out'), os.path.join(H, '..', 'audit_v11', 'ind', 'out2')
N = 'K1 K2 M8 MM S0 S R R2 P P2 Q Q2 C C2 J J2 A A2 B B2 E E2 H H2'.split(); assert len(N) == 24
same = proved = boxes = ev = deep = 0; sec = [0, 0]
for n in N:
    x, y = (open(os.path.join(d, n+'.out')).read() for d in (A, B)); st = lambda t: re.sub(r'[\d.]+s, \d+ threads', '', t); same += st(x) == st(y); proved += f'VERDICT {n}: PROVED' in x
    m = re.search(r'certified boxes (\d+).*evaluations (\d+); deepest (\d+); volume adds up to 1: yes', x); assert m, n
    boxes += int(m[1]); ev += int(m[2]); deep = max(deep, int(m[3]))
    for i, t in enumerate((x, y)): sec[i] += float(re.search(r'([\d.]+)s, \d+ threads', t)[1])
print('cases', len(N), 'proved', proved, 'identical apart from run times', same, '; boxes', boxes, 'evaluations', ev, 'deepest', deep, '; seconds ours %.0f, audit %.0f' % tuple(sec))
