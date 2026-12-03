"""Targeted search: Prelec sets with a mid-range sink z1 > 0.03 and saddle above it, X > 0 on a
log-refined grid of the closed-at-top square, D > 0 near 0. Usage: python prelec_sinksearch.py N seed"""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, diag_zeros
N = int(sys.argv[1]); random.seed(int(sys.argv[2]))
ax = sorted(set([10**(-k/4) for k in range(4, 33)] + [i/60 for i in range(1, 60)] + [1-10**(-k/4) for k in range(4, 33)]))
for k in range(N):
    a = random.uniform(0.3, 0.8); lam, L = 2.25, 1.0
    G = 1 + lam*L + random.uniform(0.05, 6)
    M = Model('prelec', a, random.uniform(0.1, 0.9), random.uniform(0.3, 1.0), random.uniform(0, 0.5), G=G, L=L, lam=lam)
    try: zs, p0, p1 = diag_zeros(M, n=1500)
    except Exception: continue
    if len(zs) < 2 or zs[0][1] != '+-' or zs[0][0] < 0.03 or not p0: continue
    Xmin = min(M.X(x, y) for x in ax for y in ax + [1.0])
    if Xmin <= 0: continue
    print((a, M.rho, M.eta, M.tau, G, [(round(z, 5), p) for z, p in zs], p0, p1, Xmin), flush=True)
