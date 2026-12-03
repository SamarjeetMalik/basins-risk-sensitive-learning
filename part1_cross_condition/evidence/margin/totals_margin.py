import re, os, glob, json, hashlib
H = os.path.dirname(os.path.abspath(__file__)); by = {}; dm = {}; T = {}
for d in ('as_run', 'as_run_co'):
    L = sorted(glob.glob(os.path.join(H, d, 'runs', '*.log'))); assert len(L) == (58 if d == 'as_run' else 9)
    for p in L:
        t = open(p).read(); n = os.path.basename(p)[:-4]; kind = n[:2]; case = n.split('_')[1]
        m = re.search(r"(\d+) evaluations, depth (\d+), certified: empty (\d+), F<=0 (\d+), NS (\d+), X>(?:0|margin) (\d+)(?:, coop (\d+))?; OPEN 0 boxes", t)
        assert m and 'VERDICT CERTIFIED: open boxes 0' in t, p
        v = [int(x or 0) for x in m.groups()]; dm[kind] = max(dm.get(kind, 0), v[1]); q = by.setdefault((kind, case), [0]*6)
        for i, j in enumerate((0, 2, 3, 4, 5, 6)): q[i] += v[j]
    for l in open(os.path.join(H, d, 'sweep.out')):
        if l.startswith('{'): r = json.loads(l); assert r['ok']; T[r['kind']] = T.get(r['kind'], 0)+r['sec']
for c, q in sorted(by.items()): print(*c, 'evaluations %d, empty %d, F<=0 %d, NS %d, X %d, coop %d, boxes %d' % (*q, sum(q[1:])))
for k in ('hi', 'lo', 'co'):
    s = [sum(q[i] for c, q in by.items() if c[0] == k) for i in range(6)]; print(k, 'TOTAL evaluations %d, empty %d, F<=0 %d, NS %d, X %d, coop %d' % tuple(s), 'boxes', sum(s[1:]), 'deepest', dm[k], 'run time h %.3f' % (T[k]/3600))
print('all boxes', sum(sum(q[1:]) for q in by.values()), 'all evaluations', sum(q[0] for q in by.values()), 'all run time h %.2f' % (sum(T.values())/3600))
