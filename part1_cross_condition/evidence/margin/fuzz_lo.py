"""verify_low's bounds and codes against 50-digit values, at a random point of random boxes (points and boxes biased to faces and to small widths).
Checks, at each point with F > 0: the code (2: E > 0 or G > 0; 4: X^ > margin; 1: F <= 0; 5: point outside the region), the NS bound and the X bound."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, os.path.join(H, '..', 'low_gamma')]
import verify_lo as L
from formulas_low import *
mp.mp.dps = 50; rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3); N = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
f = lambda z: M_(float(z))
def point(case, p):
    """box coordinates -> (g, tau, eta, om, u, s, list of (al, be)), or None if the point is not in the region of the case"""
    if case == 'N1':
        g, eta, b, h = p; u = b*h; s = 1-eta*u; om = b*b*(1-h*h)/s**2
        return None if om > f(L.OM0) or om <= 0 or u <= 0 or eta <= 0 else (g, None, eta, om, u, s, [])
    if case == 'N5':
        g, tau, om, d, v = p
        if v == 0 or d == 0: return None
        eta = d*v; return None if om > tau or eta > f(L.ET0) or d >= 1 or om <= 0 else (g, tau, eta, om, 1/v, 1-d, [])
    g, tau, eta, om, z = p[:5]
    if case in ('N3', 'N4', 'C1', 'C2'): u = z; s = 1-eta*u
    else: s = z; u = (1-s)/eta if eta > 0 else None
    if eta <= 0 or om > tau or om <= 0 or not 0 < s < 1: return None
    if case in ('N2', 'N3') and om*s*s+u*u < f(.0625): return None
    pts = []
    if case[0] == 'A' and case != 'A3': pts = [(1-s*p[5], (1-s)*(1-p[6]))]
    elif case == 'A3': pts = [((1-s)+(s-f(L.SL))*p[5], (1-s)+(s-f(L.SL))*p[6])]
    elif case[0] == 'B': pts = [(1-s*p[5], 1-p[6])]
    elif case[0] == 'C': pts = [(eta*f(L.UF)*p[6], eta*(u+(f(L.UF)-u)*p[5]))]
    if case in ('A2', 'B2', 'C2'): pts = [(b, a) for a, b in pts]
    return g, tau, eta, om, u, s, [(a/eta, b/eta) for a, b in pts if a < 1 and b < 1]
tot = {}
for case in L.ROOT:
    R = np.array(L.ROOT[case], float); D = len(R); c = R[:, 0]+(R[:, 1]-R[:, 0])*rng.random((N, D))
    sel = rng.random((N, D)); c = np.where(sel < .08, R[:, 0], np.where(sel > .92, R[:, 1], c))
    w = (R[:, 1]-R[:, 0])*10**(-6*rng.random((N, 1)))*rng.random((N, D)); q = rng.random((N, D)); q = np.where(rng.random((N, D)) < .25, np.round(q), q)
    lo = np.maximum(c-q*w, R[:, 0]); hi = np.minimum(c+(1-q)*w, R[:, 1]); P = np.clip(c, lo, hi)
    code, ns, X = L.evaluate(case, lo, hi, 0.03125); cnt = dict(pts=0, outside=0, Fneg=0, ns=0, X=0, codes=np.bincount(code, minlength=6).tolist()); bad = dict(code=0, ns=0, X=0)
    for i in range(N):
        r = point(case, [f(z) for z in P[i]])
        if r is None: cnt['outside'] += 1; continue
        g, tau, eta, om, u, s, pts = r
        if code[i] == 5: bad['code'] += 1; print('EMPTY', case, P[i].tolist(), lo[i].tolist(), hi[i].tolist()); continue
        cnt['pts'] += 1
        for t in ([M_(0), M_('.5'), f(rng.random())/2] if tau is None else [tau]):
            F, G, E, _ = FGE(g, t, eta, om, u)
            if code[i] == 1 and F > 0: bad['code'] += 1
            if F <= 0: cnt['Fneg'] += 1; continue
            if code[i] == 2 and not (E > 0 or G > 0): bad['code'] += 1
            if case == 'N1': continue
            if ns[i] > -1e299:
                cnt['ns'] += 1; e = E*(u**(2*(1-g)) if case == 'N5' else 1); bad['ns'] += not f(ns[i]) <= (max(e, G) if case != 'N5' else e)
            for al, be in pts:
                v = Xh(g, t, eta, om, F, s, al, be)
                if not mp.isfinite(v): continue
                if code[i] == 4 and not v*eta**(-2*(1-g)) > f(0.03125): bad['code'] += 1
                if X[i] > -1e299: cnt['X'] += 1; bad['X'] += not f(X[i]) <= v-f(0.03125)*eta**(2*(1-g))
    print(case, cnt, 'VIOLATIONS', bad, flush=True)
