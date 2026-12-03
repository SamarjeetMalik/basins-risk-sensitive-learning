"""verify_mid's labels and bounds against 50-digit values (formulas of low_gamma/formulas_low.py, checked there against J-based ones) at a random
point of random boxes; points and boxes are biased to faces, the corner region and small widths.  K: the label and the scaled bound."""
import sys, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, os.path.join(H, '..', 'low_gamma')]
import verify_hi as L
from formulas_low import *
mp.mp.dps = 50; rng = np.random.default_rng(int(sys.argv[1])); N = int(sys.argv[2]); f = lambda z: M_(float(z))
def GFE(g, t, eta, om, u):
    F, G, E, s = FGE(g, t, eta, om, u); return F, G, s
for case in L.ROOT:
    R = np.array(L.ROOT[case], float); D = len(R); c = R[:, 0]+(R[:, 1]-R[:, 0])*rng.random((N, D))
    sm = rng.random((N, D)) < .25; c = np.where(sm, R[:, 0]+(R[:, 1]-R[:, 0])*10**(-5*rng.random((N, D))), c); c[:, 0] = np.where(rng.random(N) < .4, .9+.05*rng.random(N), c[:, 0])
    if D == 7: c[:, 1] = np.where(rng.random(N) < .4, .5, c[:, 1]); c[:, 4] = np.where((rng.random(N) < .4) & (case[0] == 'B'), 1-10**(-4*rng.random(N)), c[:, 4])
    sel = rng.random((N, D)); c = np.where(sel < .05, R[:, 0], np.where(sel > .95, R[:, 1], c))
    w = (R[:, 1]-R[:, 0])*10**(-6*rng.random((N, 1)))*rng.random((N, D)); q = rng.random((N, D)); q = np.where(rng.random((N, D)) < .25, np.round(q), q)
    lo = np.maximum(c-q*w, R[:, 0]); hi = np.minimum(c+(1-q)*w, R[:, 1]); P = np.clip(c, lo, hi)
    code, ns, X = L.evaluate(case, lo, hi); cnt = dict(pts=0, outside=0, Fneg=0, ns=0, X=0, codes=np.bincount(code, minlength=7).tolist()); bad = dict(code=0, ns=0, X=0)
    for i in range(N):
        p = [f(z) for z in P[i]]; pts = []
        if case == 'K':
            g, eta, b, h = p; k = 1-g; u = b*h; s = 1-eta*u; om = b*b*(1-h*h)/s**2
            if om > k/4 or u > k/4 or om <= 0 or u <= 0 or eta <= 0: cnt['outside'] += 1; continue
            taus = [M_(0), M_('.5'), f(rng.random())/2]
        else:
            g, tau, eta, om, z = p[:5]; k = 1-g
            if eta <= 0: cnt['outside'] += 1; continue
            u = z if case[0] == 'C' else (1-z)/eta; s = 1-eta*u if case[0] == 'C' else z   # z itself: 1-(1-z) would turn s = 0 into 1e-51
            if om > tau or om <= 0 or u <= 0 or not 0 < s < 1 or (om <= k/4 and u <= k/4): cnt['outside'] += 1; continue
            taus = [tau]; pts = [(1-s*p[5], 1-p[6])] if case[0] == 'B' else [(eta*f(L.UF)*p[6], eta*(u+(f(L.UF)-u)*p[5]))]
            if case[1] == '2': pts = [(b_, a_) for a_, b_ in pts]
        if code[i] == 5: bad['code'] += 1; print('EMPTY', case, P[i].tolist(), lo[i].tolist(), hi[i].tolist()); continue
        cnt['pts'] += 1
        for t in taus:
            F, G, _ = GFE(g, t, eta, om, u)
            if code[i] == 1 and F > 0: bad['code'] += 1
            if case == 'K':
                if code[i] == 2 and not G > 0: bad['code'] += 1
                if ns[i] > -1e299:
                    # the scaled bound: min(A^(1+k) G_a, Q^(1+k) G_b)
                    _, Fa, Fb, Ea, Eb = parts(g, eta, om, u); A = om*s*s+2*s*u+u*u; Q = om*s*s+s*u+u*u; h_ = eta*(2*g-1)
                    cnt['ns'] += 1; bad['ns'] += not f(ns[i]) <= min(A**(1+k)*(s*Ea-h_*Fa), Q**(1+k)*(s*Eb-h_*Fb))
                continue
            if F <= 0: cnt['Fneg'] += 1; continue
            if code[i] == 2 and not G > 0: bad['code'] += 1
            if ns[i] > -1e299: cnt['ns'] += 1; bad['ns'] += not f(ns[i]) <= G
            for a, b in pts:
                if a >= 1 or b >= 1: continue
                v = Xh(g, t, eta, om, F, s, a/eta, b/eta)
                if not mp.isfinite(v): continue
                if code[i] == 4 and not v > k/4: bad['code'] += 1
                if code[i] == 6 and not v*eta**(-2*k) > k/4: bad['code'] += 1
                if X[i] > -1e299: cnt['X'] += 1; bad['X'] += not f(X[i]) <= v-k/4
    print(case, cnt, 'VIOLATIONS', bad, flush=True)
