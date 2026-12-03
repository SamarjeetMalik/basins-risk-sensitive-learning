"""Search Prelec (and power-linear mixture) parameter sets for the hypotheses of Theorem A:
an interior saddle on the diagonal and X > 0 on the whole square (checked on a log-refined grid).
Also records the zeros of the edge function g(., 1) below the top saddle, to look for
edge endpoints of separatrices (case (b) for non-power w).
Usage: nice -n 10 python prelec_search.py [nsets] [seed]
"""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, diag_zeros

nsets = int(sys.argv[1]) if len(sys.argv) > 1 else 400
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
ax = sorted(set([10**(-k/4) for k in range(4, 33)] + [i/60 for i in range(1, 60)] + [1-10**(-k/4) for k in range(4, 33)]))

def edge_zeros(M, smax):
    qs = [q for q in ax if q < smax] + [smax]
    v = [M.g(q, 1.0) for q in qs]
    out = []
    for i in range(len(qs)-1):
        if v[i]*v[i+1] < 0:
            a, b = qs[i], qs[i+1]
            for _ in range(80):
                c = (a+b)/2
                if M.g(a, 1.0)*M.g(c, 1.0) <= 0: b = c
                else: a = c
            out.append(((a+b)/2, 'down' if v[i] > 0 else 'up'))
    return out

found = []
stats = dict(sets=0, saddle=0, coop=0, edge=0, up=0)
for k in range(nsets):
    fam = random.choice(['prelec', 'prelec', 'mix'])
    par = random.uniform(0.4, 0.95) if fam == 'prelec' else (random.uniform(0.3, 0.9), random.uniform(0.1, 0.5))
    lam, L = 2.25, 1.0
    G = 1 + lam*L*math.exp(random.uniform(-0.5, 1.5))
    M = Model(fam, par, random.uniform(0.1, 0.9), random.uniform(0.2, 1.0), random.uniform(0, 0.5),
              G=G, L=L, lam=lam)
    stats['sets'] += 1
    try:
        zs, pos0, pos1 = diag_zeros(M, n=3000)
    except (ValueError, OverflowError, ZeroDivisionError):
        continue
    sad = [z for z, p in zs if p == '-+']
    if not sad: continue
    stats['saddle'] += 1
    Xmin = min(M.X(x, y) for x in ax for y in ax + [1.0])
    ez = edge_zeros(M, sad[-1])
    ez = [(q, t) for q, t in ez if M.D(math.sqrt(q)) < 0]
    if ez: stats['edge'] += 1
    if any(t == 'up' for q, t in ez): stats['up'] += 1
    if Xmin > 0: stats['coop'] += 1
    rec = (fam, par, M.rho, M.eta, M.tau, G, [(round(z, 5), p) for z, p in zs], pos0, pos1, Xmin, ez)
    if Xmin > 0 or ez: found.append(rec)
print(stats)
for r in found:
    print(r)
