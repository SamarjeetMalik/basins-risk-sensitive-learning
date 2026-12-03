"""Power weighting, C > 0: the edge function q -> g(q,1) is
   gam [ (C+tau) rho^gam q^(gam-1) - (1-tau)(eta-rho) (eta-(eta-rho) q)^(gam-1) ],
so it has at most one zero on (0,1), and g(.,1) < 0 to the right of it (Proposition edge-power).
Checks the closed form against model.g and counts sign changes on a fine grid.
Usage: python power_edge_check.py"""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model
random.seed(5)
worst = 0; multi = 0; up = 0; withzero = 0; N = 20000
qs = sorted(set([10**(-k/10) for k in range(1, 120)] + [i/2000 for i in range(1, 2000)] + [1-10**(-k/10) for k in range(10, 120)]))
for k in range(N):
    gam = random.uniform(0.01, 0.999); rho = random.uniform(0.01, 0.99); eta = random.uniform(0.01, 1.0)
    tau = random.uniform(0, 0.5); C = math.exp(random.uniform(-6, 3))
    M = Model('power', gam, rho, eta, tau, C=C)
    cf = lambda q: gam*((C+tau)*rho**gam*q**(gam-1) - (1-tau)*(eta-rho)*(eta-(eta-rho)*q)**(gam-1))
    for q in (0.013, 0.37, 0.91):
        a, b = M.g(q, 1.0), cf(q); worst = max(worst, abs(a-b)/(1+abs(a)))
    v = [M.g(q, 1.0) for q in qs]
    ch = [(v[i] > 0, v[i+1] > 0) for i in range(len(v)-1) if (v[i] > 0) != (v[i+1] > 0)]
    if ch: withzero += 1
    if len(ch) > 1: multi += 1
    if any(not a and b for a, b in ch): up += 1
print("random power sets with C>0: %d; closed-form max rel. error %.1e" % (N, worst))
print("sets with a zero of g(.,1): %d; with more than one sign change: %d; with an upward crossing: %d" % (withzero, multi, up))
