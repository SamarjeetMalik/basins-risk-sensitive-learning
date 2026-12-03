import re, os, glob, json
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'as_run'); by = {}; T = {}; dm = 0
L = sorted(glob.glob(os.path.join(H, 'runs', '*.log'))); assert len(L) == 45
for l in open(os.path.join(H, 'sweep.out')):
    if l.startswith('{'): r = json.loads(l); assert r['ok']; T[r['name']] = r['sec']
assert len(T) == 45
for p in L:
    t = open(p).read(); n = os.path.basename(p)[:-4]; kind, case = n.split('_')[:2]
    m = re.search(r"(\d+) evaluations, depth (\d+), certified: empty (\d+), F<=0 (\d+), NS (\d+)(?:, UQ (\d+))?, X>margin (\d+)(?:, hand (\d+))?; OPEN 0 boxes", t); assert m and 'VERDICT CERTIFIED: open boxes 0' in t, p
    v = [int(x or 0) for x in m.groups()]; dm = max(dm, v[1]); c = case[0] if case in ('P1','P2','Q1','Q2','L1','L2','H1','H2') else ('B' if kind == 'lo' else case)
    q = by.setdefault(c, [0]*9); q[0] += 1
    for i, j in enumerate((0, 2, 3, 4, 5, 6, 7)): q[i+1] += v[j]
    q[8] += T[n]
for c, q in by.items(): print(c, 'runs %d evaluations %d empty %d F<=0 %d NS %d UQ %d X %d hand %d sec %.1f' % tuple(q), 'boxes', sum(q[2:8]))
print('ALL boxes', sum(sum(q[2:8]) for q in by.values()), 'evaluations', sum(q[1] for q in by.values()), 'deepest', dm, 'hours %.2f' % (sum(T.values())/3600))
