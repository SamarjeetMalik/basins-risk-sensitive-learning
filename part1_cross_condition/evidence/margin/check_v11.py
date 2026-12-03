"""Our own check of audit points m1 (the limit C -> 0+, then (x,y) -> (0,0)) and m2 (fixed points as gamma, rho -> 0)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas_margin import *
mp.mp.dps = 50
for eta in ('1', '0.99', '0.95'):
    for g in ('0.08', '0.1', '0.12'):
        g_, e_, t = M_(g), M_(eta), M_('.5'); best = None
        for r0 in ('.36', '.40', '.44', '.46', '.48', '.49'):
            for d0 in ('.05', '.08', '.12', '.2', '.3'):
                try: r, d = mp.findroot(lambda r, d: C.FG(g_, t, e_, r, d), (M_(r0), M_(d0)), tol=1e-40)
                except Exception: continue
                if 0 < r < t*e_**2 and 0 < d < 1 and max(map(abs, C.FG(g_, t, e_, r, d))) < 1e-30:
                    v = (1-g_)*(r-t*e_**2)+g_*(1+r-e_)
                    if best is None or v < best[0]: best = (v, r, 1-d)
        print('tau 1/2, eta', eta, 'gamma', g, 'limit, rho, s:', [mp.nstr(q, 8) for q in best] if best else None)
g, r = M_('1e-4'), M_('1e-16'); e = mp.sqrt(r); t = M_('.5'); best = None
for d in (M_(10)**(-M_(j)/4) for j in range(20, 50)):
    F, G = C.FG(g, t, e, r, d)
    if F > 0 and G <= 0:
        v = C.Xab(g, t, e, r, F, 1-d, M_('.5'), M_('.5')); v0 = C.Xab(g, t, e, r, M_(0), 1-d, M_('.5'), M_('.5'))
        if best is None or v < best[0]: best = (v, v0, d, G)
print('m2: gamma 1e-4, rho 1e-16, x = y = 1/2: X/(S gamma), without C term, 1-s, G:', [mp.nstr(q, 6) for q in best])
