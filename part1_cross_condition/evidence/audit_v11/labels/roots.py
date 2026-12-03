"""Compare every run's starting box (as printed by tile.py, which also proved the boxes fill it) with the list typed here from the paper; check the gamma cuts; add up counts."""
import re, json, collections, os
H = os.path.dirname(os.path.abspath(__file__)); L = [l for i in (0, 1) for l in open(f'{H}/tile_{i}.out') if 'fills' in l]
assert [open(f'{H}/tile_{i}.out').read().strip().split('\n')[-1] for i in (0, 1)] == ['bad 0']*2
g = [0, 3/32]; t = [0, .5]; e = [0, 3.163]; l = [0, .74]; u = [0, 1]; Iw = [.1, .5]
rest = {'hi_K': [u, [0, .45], u], 'hi_B': [t, [.1, 1], t, u, u, u], 'hi_C': [t, [0, .1], t, u, u, u],
 'lo_N1': [u, [0, .25], u], 'lo_N2': [t, [.08, 1], [0, .1], u], 'lo_N3': [t, [0, .08], [0, .1], [0, 7]], 'lo_N4': [Iw, [0, .08], Iw, [0, 7]], 'lo_N5': [t, t, u, [0, .143]], 'lo_N6': [Iw, [.08, 1], Iw, [0, .43]],
 'lo_A': [Iw, [.08, 1], Iw, [.43, 1], u, u], 'lo_B': [Iw, [.08, 1], Iw, u, u, u], 'lo_C': [Iw, [0, .08], Iw, [0, 6.4], u, u],
 'co_T1': [t, [.08, 1], [0, .1], u], 'co_T2': [t, [0, .08], [0, .1], [0, 7]], 'co_S1': [t, e, l, [1.3, 2]], 'co_S2': [t, e, u, t], 'co_R': [t, e, l, [0, 1.3], u, u], 'co_P': [t, e, l, [0, 1.3], u, u], 'co_Q': [t, e, u, [0, .25], [0, 1.3], u]}
G = {'hi_K': (.5, .95), 'hi_B': (.5, .95), 'hi_C': (.5, .95), 'lo_N1': (0, .5), 'lo_N2': (0, .5), 'lo_N3': (0, .5), 'lo_N4': (0, .12), 'lo_N5': (0, .12), 'lo_N6': (0, .12), 'lo_A': (0, .12), 'lo_B': (.12, .5), 'lo_C': (.12, .5)}
cuts = collections.defaultdict(list); tot = collections.Counter(); nb = collections.Counter(); deep = collections.Counter()
for s in L:
    m = re.match(r'(\w+)_leaves.npz (\d+) fills (\w+) depth (\d+) root (\[.*?\]) (\[.*?\]) codes (\[.*\])', s); nm = m[1]; assert m[3] == 'True'
    lo, hi, c = map(json.loads, (m[5], m[6], m[7])); k2 = '_'.join(nm.split('_')[:2]); k = k2 if k2 in rest else k2[:-1]
    assert [[a, b] for a, b in zip(lo, hi)][1:] == rest[k], nm
    cuts[k2].append((lo[0], hi[0])); fam = nm[:2]; nb[fam] += int(m[2]); deep[fam] = max(deep[fam], int(m[4]))
    for i, v in enumerate(c): tot[fam, i] += v
for k2, c in sorted(cuts.items()):
    c.sort(); k = k2 if k2 in rest else k2[:-1]; a, b = G.get(k, (0, 3/32)); assert c[0][0] == a and c[-1][1] == b and all(p[1] == q[0] for p, q in zip(c, c[1:])); print(k2, [p[0] for p in c]+[c[-1][1]])
print(len(L), 'runs; boxes', dict(nb), sum(nb.values()), 'labels', {str(k): v for k, v in sorted(tot.items()) if v}, 'deepest (tree)', dict(deep))
