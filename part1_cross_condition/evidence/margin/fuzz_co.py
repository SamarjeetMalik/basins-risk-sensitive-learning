"""verify_co's labels and bounds against 50-digit values at random points of random boxes (biased to faces, corners and small widths)."""
import sys, os, numpy as np
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
import verify_co as L
from formulas_co import *
mp.mp.dps = 50; rng = np.random.default_rng(int(sys.argv[1])); N = int(sys.argv[2]); f = lambda z: M_(float(z)); MM = f(0.03125); tot = 0
for case in L.ROOT:
    R = np.array(L.ROOT[case], float); D = len(R); w0 = R[:, 1]-R[:, 0]; c = R[:, 0]+w0*rng.random((N, D))
    c = np.where(rng.random((N, D)) < .3, R[:, 0]+w0*10**(-6*rng.random((N, D))), c)
    if D == 7: # often near tau e^2 = 1 and inside the gap
        c[:, 3] = np.where((rng.random(N) < .5) & (case[0] != 'Q'), np.minimum(c[:, 3], .18*rng.random(N)), c[:, 3]); c[:, 1] = np.where(rng.random(N) < .3, np.minimum(.5, .999999/np.maximum(c[:, 2], 1e-3)**2), c[:, 1])
    sel = rng.random((N, D)); c = np.where(sel < .04, R[:, 0], np.where(sel > .96, R[:, 1], c))
    w = w0*10**(-6*rng.random((N, 1)))*rng.random((N, D)); q = rng.random((N, D)); q = np.where(rng.random((N, D)) < .25, np.round(q), q)
    lo = np.maximum(c-q*w, R[:, 0]); hi = np.minimum(c+(1-q)*w, R[:, 1]); Pt = np.clip(c, lo, hi)
    code, ns, X = L.evaluate(case, lo, hi); cnt = dict(pts=0, outside=0, ns=0, X=0, codes=np.bincount(code, minlength=6).tolist()); bad = dict(code=0, ns=0, X=0); tight = M_(9)
    for i in range(N):
        p = [f(z) for z in Pt[i]]; g, t = p[:2]; k = 1-g; val = []; scale = M_(1)
        if case in ('T1', 'T2'):
            eta, om, z = p[2:]
            if eta == 0: cnt['outside'] += 1; continue
            u = z if case == 'T2' else (1-z)/eta; s = 1-eta*u if case == 'T2' else z
            if om <= 0 or not 0 < s < 1 or om*s*s+u*u < f(.0625): cnt['outside'] += 1; continue
            G = Geta(g, t, eta, om, u)
        else:
            e = p[2]
            if case == 'S2':
                d, v = p[3:]
                if v == 0 or d == 0 or d >= 1: cnt['outside'] += 1; continue
                l = d*v; z = 1/v
            elif case[0] == 'Q': a, r, z, cc = p[3:]; l = r*a
            else: l, z = p[3:5]
            if l <= 0 or l*z >= 1 or t*e*e > 1 or e*l > 1 or l*l*(1-t*e*e) > M_(1)/29 or l > f(.74): cnt['outside'] += 1; continue
            G = Gcov(g, t, e, l*z, 1/z) if case == 'S2' else Gco(g, t, e, l, z); s = 1-l*z
            if case[0] == 'Q':
                A, B_ = (a, l*z*cc) if case == 'Q1' else (l*z*cc, a)
            elif case == 'R': A, B_ = l*(z+(f(L.D_)-z)*p[5]), l*(z+(f(L.D_)-z)*p[6])
            elif case[0] == 'P':
                A, B_ = l*(z+(f(L.U_)-z)*p[5]), l*z*p[6]
                if case == 'P2': A, B_ = B_, A
            if D == 7 and A < 1 and B_ < 1 and (z > 0 or True):
                q1 = l*l*(1-A)*(1-B_)+A*B_
                if q1 > 0: val.append(C.Xab(g, t, e*l, l*l, M_(0), s, A, B_))
        if D == 7 and (A > 1 or B_ > 1): cnt['outside'] += 1; continue   # not in the unit square
        if code[i] == 5: bad['code'] += 1; print('EMPTY', case, Pt[i].tolist()); continue
        cnt['pts'] += 1
        if code[i] == 2 and not G > 0: bad['code'] += 1
        if ns[i] > -1e299: cnt['ns'] += 1; bad['ns'] += not f(ns[i]) <= G
        for v in val:
            if not mp.isfinite(v): continue
            if code[i] == 4 and not v > MM: bad['code'] += 1
            if X[i] > -1e299:
                cnt['X'] += 1; ref = v-MM if case[0] == 'Q' else (v-MM)*l**(2*k)
                bad['X'] += not f(X[i]) <= ref; tight = min(tight, (ref-f(X[i]))/(abs(ref)+MM))
    tot += cnt['pts']; print(case, cnt, 'VIOLATIONS', bad, 'smallest relative gap of the X bound', mp.nstr(tight, 3), flush=True)
print('points in the regions', tot)
