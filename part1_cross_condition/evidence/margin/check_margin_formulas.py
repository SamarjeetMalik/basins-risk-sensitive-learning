import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas_margin import *
random.seed(8); U = lambda a, b: M_(a)+(M_(b)-M_(a))*M_(random.random()); err = M_(0); n = 0
bad = dict(Fr=0, coop_hi=0, coop_lo=0, far=0, farF=0); mn = [M_(9)]*3
for i in range(30000):
    g = random.choice([U(0, 1), U(0, .12), M_('.5'), M_(10)**-U(1, 8), 1-M_(10)**-U(1, 8)]); k = 1-g; t = random.choice([M_('.5'), U(0, .5), M_(10)**-U(0, 6)/2, M_(0)]); eta = random.choice([M_(1), U(0, 1), M_(10)**-U(0, 6)])
    rho = random.choice([U(0, 1), M_(10)**-U(0, 8), t*eta**2, t*eta**2*(1+M_(10)**-U(0, 6)), (1-t)*eta*U(0, 1), (1-t)*eta]); rho = min(rho, 1-M_(10)**-9)
    if rho <= 0: continue
    l = mp.sqrt(rho); e = eta/l; dl = random.choice([U(0, 1), min(l*M_(10)**U(-3, 1), M_('.999')), M_(10)**-U(0, 9)])
    if not 0 < dl < 1: continue
    f, E, s, _ = fE(g, t, e, l, dl/l); F, G = C.FG(g, t, eta, rho, dl); n += 1
    a, b = random.choice([M_(0), U(0, 1)]), U(0, 1); w = M_(10)**-U(0, 3); a, b = (a, b) if random.random() < .5 else (a*w, b)
    if i % 5 == 0:
        err = max(err, abs(F-l**(1-2*k)*f)/(1+abs(F)), abs(G-l**(-2*k)*((1-2*g)*l*f+s*E))/(1+abs(G)), abs(C.Xab(g, t, eta, rho, F, s, a, b)-l**(-2*k)*Xt(g, t, e, l, f, s, a/l, b/l))/(1+abs(C.Xab(g, t, eta, rho, F, s, a, b))))
    L = (1-t)*eta-rho
    if rho >= t*eta**2:
        if L >= 0:                                           # F_R >= L - delta (k - 1/2)^+
            bad['Fr'] += (F > 0 or k <= M_('.5')) and F < L-dl*max(k-M_('.5'), 0)-M_(10)**-40
        if F > 0:
            for A_, B_ in ((a, b), (b, a)):
                if min(1-A_, 1-B_) > s or max(A_, B_) >= 1: A_, B_ = (dl, B_) if random.random() < .5 else (A_, dl)
                if max(A_, B_) >= 1 or min(1-A_, 1-B_) > s: continue
                v = C.Xab(g, t, eta, rho, F, s, A_, B_); Q1 = rho*(1-A_)*(1-B_)+A_*B_+eta*(A_*(1-B_)+B_*(1-A_))
                if g >= .5: lb = g*(1-t*eta); bad['coop_hi'] += v < lb-M_(10)**-40; mn[0] = min(mn[0], v/g)
                else: lb = g/3; bad['coop_lo'] += v < lb-M_(10)**-40; mn[1] = min(mn[1], v/g)
    elif eta < 1 and max(a, b) > 0:                          # far bound: X/(S gamma) > gamma (1-eta) - k tau/max(al, be)
        v = C.Xab(g, t, eta, rho, M_(0), s, a, b) if max(a, b) < 1 else None
        if v is not None: lb = g*(1-eta)-k*t*eta/max(a, b); bad['far'] += (lb > 0 and not v > lb)
print(n, "points; identities max error", mp.nstr(err, 3), "; violations", bad, "; smallest X/(S gamma)/gamma for rho >= tau eta^2: gamma >= 1/2", mp.nstr(mn[0], 5), "(proved 1/2), gamma < 1/2", mp.nstr(mn[1], 5), "(proved 1/3)")
print("F region: gamma 2^((1-gamma)/gamma) at 0.12:", mp.nstr(M_('.12')*2**(M_('.88')/M_('.12')), 6), "; (6/7)^2/2 =", mp.nstr(M_(36)/98, 6))
