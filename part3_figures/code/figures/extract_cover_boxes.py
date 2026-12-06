"""Extract the certified boxes of Theorem thm:cover (the first run and refinement passes 1-5) into one compact array file,
for the figures of the uncertified set (figures_extra.py).  Reads the same json files that code/cover_volume.py summed into
logs/cover_volume_r5.log; checks that the box counts agree with that log.  Output: logs/derived/cover_boxes.npz with
lo, hi (n x 4: gamma, rho, eta, tau) and pas (0 = first run, k = pass k).  Not part of any proof."""
import json, os, re, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); LOGS = os.path.join(HERE, '..', '..', 'logs')
files = ['cover_run_main.json'] + ['cover_refine_r%d.json' % k for k in range(1, 6)]
expect = [int(n) for n in re.findall(r'boxes (\d+) admissible', open(os.path.join(LOGS, 'cover_volume_r5.log')).read())][:6]
K = ('g', 'rho', 'eta', 'tau'); LO, HI, P = [], [], []
for k, f in enumerate(files):
    d = json.load(open(os.path.join(LOGS, f))); c = d.get('certified', d.get('ok', []))
    assert len(c) == expect[k], (f, len(c), expect[k])
    LO.append(np.array([[b[q][0] for q in K] for b, _ in c])); HI.append(np.array([[b[q][1] for q in K] for b, _ in c])); P.append(np.full(len(c), k, np.int8))
    print(f, len(c), flush=True); del d, c
lo, hi, pas = np.vstack(LO), np.vstack(HI), np.concatenate(P)
np.savez_compressed(os.path.join(LOGS, 'derived', 'cover_boxes.npz'), lo=lo, hi=hi, pas=pas)
w = hi - lo
for j, q in enumerate(K): print(q, 'widths:', sorted(set(np.round(w[:, j], 10)))[:12])
print('total', len(lo))
