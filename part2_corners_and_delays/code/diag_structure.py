"""Diagnostic (not a proof): at parameter points where NO constants pass Lemma 9.21 (diag_uncovered.py, 'NONE'),
does the geometric structure of Theorem 9.22 still exist on a fine grid?
Structure (as in uniform_mid4_validate.py): drained cusps S = {x <= a(1-y)^p}, its mirror, a drained square
{x,y <= ell}; g(x,y) < 0 and g(y,x) < 0 on the cusp, and X > 0 on the rest W.
If a grid search finds (a, p, ell) with this structure, the failure is the conservatism of the inequality chain
(worst-endpoint bounds in (Kc*)); if X < 0 is unavoidable, the structure itself fails there.
Also reports where X < 0 lies.  Controls: a few points that DID pass (ok16) must show the structure."""
import json, numpy as np, sys
from model import Weight, Game
u = np.concatenate([np.geomspace(1e-12, 1e-2, 80), np.linspace(0.01, 0.99, 300), 1 - np.geomspace(1e-2, 1e-12, 80)])
XX, YY = np.meshgrid(u, u)   # XX[i,j] = u[j], YY[i,j] = u[i]

def Xrel(gm, x, y):
    """central difference with a step relative to the distance from the y-edges (model.X uses h=1e-7, which
    leaves [0,1] when y<1e-7 or 1-y<1e-7, exactly the corner regime that matters)."""
    h = 1e-4 * np.minimum(y, 1 - y)
    return (gm.g(x, y + h) - gm.g(x, y - h)) / (2 * h)

def structure(g, rho, eta, tau, C):
    gm = Game(Weight("power", gamma=g), 2, 1, 1, rho, eta, tau, (1 - C) / ((1 - rho) / rho) ** g)
    with np.errstate(all="ignore"):
        G1 = gm.g(XX, YY); G2 = gm.g(YY, XX); X = Xrel(gm, XX, YY)
    negX = (X <= 0)
    best = None
    for p in (1.05, 1.2, 1.5, 2.0, 3.0, 5.0, 8.0):
        if p >= (2 - g) / (1 - g): continue
        for ell in np.linspace(0.05, 0.999, 12) / (1 + rho):
            Sq = (XX <= ell) & (YY <= ell)
            for a in np.geomspace(1e-12, 1, 40):
                S = XX <= a * (1 - YY) ** p; Sm = YY <= a * (1 - XX) ** p
                if np.nanmax(np.where(S, G1, -np.inf)) >= 0 or np.nanmax(np.where(S, G2, -np.inf)) >= 0: break   # larger a only worse
                W = ~(S | Sm | Sq)
                bad = int((negX & W).sum())
                if best is None or bad < best[0]: best = (bad, p, ell, a)
                if bad == 0: return True, best, None
    W = negX
    loc = None
    if W.any():
        i, j = np.nonzero(W)
        loc = dict(n=int(W.sum()), x_range=(float(u[j].min()), float(u[j].max())), y_range=(float(u[i].min()), float(u[i].max())),
                   min_1my=float((1 - u[i]).min()), min_x_at_negX=float(u[j].min()))
    return False, best, loc

if __name__ == "__main__":
    lines = open("../logs/diag_uncovered.log").read().splitlines()
    pts = [("NONE", eval(l[5:])) for l in lines if l.startswith("NONE")]
    ctl = [("ok16", eval(l[5:l.index("} {") + 1])) for l in lines if l.startswith("ok16")][:6]
    tot = {"NONE": [0, 0], "ok16": [0, 0]}
    for tag, x in ctl + pts:
        g, rho, eta, tau = x["g"], x["rho"], x["eta"], x["tau"]
        Clo = max(-tau, (1 - tau) * eta / rho - 1)
        for f in (0.1, 0.5, 0.9):
            C = Clo * f     # C in (Clo, 0)
            ok, best, loc = structure(g, rho, eta, tau, C)
            tot[tag][0] += 1; tot[tag][1] += ok
            print(tag, x, "C=%.4f" % C, "structure on grid:", ok, "best(#X<=0 in W, p, ell, a):", best, "X<=0 region:", loc, flush=True)
    print("SUMMARY", {k: "%d of %d (point, C) pairs show the structure" % (v[1], v[0]) for k, v in tot.items()})
