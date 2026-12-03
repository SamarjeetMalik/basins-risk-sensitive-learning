"""Diagnostic (not a proof), replacing diag_structure.py, whose float X was noise near y = 1
(a float y = 1 - 1e-12 cannot resolve a step of 1e-16).  Here g and X = d g/dy are evaluated in mpmath at 40
digits on a (x, u = 1 - y) grid with y = 1 - u held exactly; X by central difference with h = 1e-6 min(y, 1-y).
Question: at points where NO constants pass Lemma 9.21 ('NONE' in diag_uncovered.log), does the structure of
Theorem 9.22 (drained cusps x <= a(1-y)^p and mirror, drained square <= ell, g<0 on the cusps, X>0 elsewhere)
exist on the grid?  Controls ('ok16', points that pass) must show it.
Usage: python diag_structure_mp.py [n_none] [n_ctl]"""
import sys, numpy as np
from multiprocessing import Pool
from mpmath import mp, mpf
mp.dps = 40
from model import Weight, Game

small = [mpf(10) ** (-k / mpf(4)) for k in range(8, 49)]          # 1e-2 .. 1e-12
mid = [mpf(i) / 100 for i in range(2, 99, 2)]
# coordinates as (value, distance to 1) pairs so that 1 - v is exact
pts = [(s, 1 - s) for s in reversed(small)] + [(m, 1 - m) for m in mid] + [(1 - s, s) for s in small]
V = [p[0] for p in pts]; D1 = [p[1] for p in pts]
n = len(pts)
Vf = np.array([float(v) for v in V]); Df = np.array([float(d) for d in D1])

def fields(args):
    g, rho, eta, tau, C = args
    gm = Game(Weight("power", gamma=mpf(g)), 2, 1, 1, mpf(rho), mpf(eta), mpf(tau), (1 - mpf(C)) / ((1 - mpf(rho)) / mpf(rho)) ** mpf(g))
    G = np.zeros((n, n)); X = np.zeros((n, n))
    for i in range(n):          # y index
        y = V[i]; h = mpf("1e-6") * min(y, D1[i])
        for j in range(n):      # x index
            x = V[j]
            G[i, j] = float(gm.g(x, y))
            X[i, j] = float((gm.g(x, y + h) - gm.g(x, y - h)) / (2 * h))
    return G, X

def structure(g, rho, eta, tau, C):
    G, X = fields((g, rho, eta, tau, C))
    XX, YY = np.meshgrid(Vf, Vf); UX, UY = np.meshgrid(Df, Df)   # UY = 1 - y exactly-ish
    G2 = G.T                                                       # g(y, x) on the same grid
    negX = X <= 0
    best = None
    for p in (1.05, 1.2, 1.5, 2.0, 3.0, 5.0, 8.0):
        if p >= (2 - g) / (1 - g): continue
        for ell in np.linspace(0.05, 0.999, 12) / (1 + rho):
            Sq = (XX <= ell) & (YY <= ell)
            for a in np.geomspace(1e-12, 1, 40):
                S = XX <= a * UY ** p; Sm = YY <= a * UX ** p
                if (G[S] >= 0).any() or (G2[S] >= 0).any(): break
                W = ~(S | Sm | Sq)
                bad = int((negX & W).sum())
                if best is None or bad < best[0]: best = (bad, p, float(ell), float(a))
                if bad == 0: return True, best, None
    i, j = np.nonzero(negX & ~((XX <= ell) & (YY <= ell)))
    loc = None
    if len(i):
        loc = dict(n=int(len(i)), x_min=float(Vf[j].min()), x_max=float(Vf[j].max()), oneminusy_min=float(Df[i].min()), oneminusy_max=float(Df[i].max()))
    return False, best, loc

def job(a):
    tag, x, C = a
    ok, best, loc = structure(x["g"], x["rho"], x["eta"], x["tau"], C)
    return tag, x, C, ok, best, loc

if __name__ == "__main__":
    nn = int(sys.argv[1]) if len(sys.argv) > 1 else 29; nc = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    lines = open("../logs/diag_uncovered.log").read().splitlines()
    none = [("NONE", eval(l[5:])) for l in lines if l.startswith("NONE")][:nn]
    ctl = [("ok16", eval(l[5:l.index("} {") + 1])) for l in lines if l.startswith("ok16")][:nc]
    jobs = []
    for tag, x in ctl + none:
        Clo = max(-x["tau"], (1 - x["tau"]) * x["eta"] / x["rho"] - 1)
        for f in (0.1, 0.5, 0.9): jobs.append((tag, x, Clo * f))
    tot = {"NONE": [0, 0], "ok16": [0, 0]}
    with Pool(10) as P:
        for tag, x, C, ok, best, loc in P.imap(job, jobs):
            tot[tag][0] += 1; tot[tag][1] += ok
            print(tag, x, "C=%.4f" % C, "structure:", ok, "best(#X<=0 in W, p, ell, a):", best, "X<=0 outside square:", loc, flush=True)
    print("SUMMARY", {k: "%d of %d (point, C) pairs show the structure" % (v[1], v[0]) for k, v in tot.items()})
