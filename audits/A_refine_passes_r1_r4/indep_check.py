"""Independent box checker for Lemma 9.21 (lem:Cfree), written from the manuscript text
(sections_new.tex lines 520-543, with thm:miduniform and prop:Kcstar), NOT from cover_verify_mpfr.py.
Interval library: mpmath.iv (outward-rounded endpoint arithmetic).  Every power is exp(e*log b);
every exp/log result is additionally widened by a relative 2^-100 (prec 113), so a few ulps of
error in mpmath's elementary functions cannot produce a false enclosure.
Returns (status, reason, min_margin) with status in {"proved","unresolved","bad-input"}."""
import mpmath
from mpmath import iv, mpf
iv.prec = 113
mpmath.mp.prec = 113
W = mpf(2) ** -100
def I(a, b=None):
    return iv.mpf([a, a if b is None else b])
def widen(x):
    a, b = LO(x), HI(x)
    a = a - abs(a) * W; b = b + abs(b) * W
    return iv.mpf([a, b])
def ilog(x):
    assert LO(x) > 0, "log of non-positive interval"
    return widen(iv.log(x))
def iexp(x):
    return widen(iv.exp(x))
def ipow(b, e):
    return iexp(e * ilog(b))
def LO(x): return mpmath.mp.make_mpf(x._mpi_[0])
def HI(x): return mpmath.mp.make_mpf(x._mpi_[1])
def pos(x):
    return iv.mpf([max(LO(x), 0), max(HI(x), 0)])
def imax(x, y):
    return iv.mpf([max(LO(x), LO(y)), max(HI(x), HI(y))])
LOG10 = None
def check_box(box, ch, N, M, want_margin=False):
    global LOG10
    if LOG10 is None: LOG10 = ilog(I(10))
    G = I(*box["g"]); R = I(*box["rho"]); E = I(*box["eta"]); T = I(*box["tau"])
    p, al, sg, ell = (mpf(ch[k]) for k in ("p", "alpha", "sigma", "ell"))
    one = I(1)
    margins = []
    def need(cond_lo, cond_hi, name):
        # require cond_lo > cond_hi (lower bound of the larger side above upper bound of the smaller side)
        if not cond_lo > cond_hi: raise Fail(name)
        margins.append((name, float((cond_lo - cond_hi) / abs(cond_hi)) if cond_hi != 0 else float("inf")))
    # parameter ranges the lemma and Thm miduniform assume
    if not (box["tau"][0] > 0 and box["tau"][1] <= 0.5 and box["eta"][0] > 0 and box["eta"][1] <= 1
            and box["g"][0] > 0 and box["g"][1] < 1 and box["rho"][0] > 0):
        return "bad-input", "parameter range", None
    if not (al > 0 and sg > 0 and ell > 0 and p > 1): return "unresolved", "constants not positive / p<=1", None
    try:
        # 1 < p < (2-g)/(1-g) = 1 + 1/(1-g): smallest at g = g_lo (exact monotone form)
        pmax_lo = LO(one + one / (one - I(box["g"][0])))
        need(pmax_lo, p, "p<pmax")
        # ell < 1/(1+rho)
        need(mpf(1), HI(I(ell) * (one + R)), "ell(1+rho)<1")
        Kmax = iexp(ilog(T) / (one - G))                    # tau^(1/(1-g))
        need(mpf(1), HI(I(al) * Kmax * (one + R)), "alpha Kmax(1+rho)<1")
        theta = I(sg) / (I(ell) * I(al))
        need(mpf(1), HI(theta), "theta<1")
        # (Xs): g rho^g sigma^(g-1) < R0
        R0 = (one - G) * (R - T * E * E) + G * (one + R - E)
        lhs = G * iexp(G * ilog(R)) * iexp((G - one) * ilog(I(sg)))
        need(LO(R0), HI(lhs), "Xs")
        # (Gc_j), scaled; u_j = u_m j/N, u_m = rho/(1+rho) = 1 - 1/(1+rho)
        um = one - one / (one + R)
        logR = ilog(R); logal = ilog(I(al))
        for j in range(1, N + 1):
            tj = I(j) / I(N); tl = I(j - 1) / I(N)
            uj = um * tj; ul = um * tl
            L = iexp(G * logR + (G - one) * logal + (I(p) - one) * (G - one) * ilog(uj) + G * ilog(one - uj))
            d3 = R * (one - tl)                               # d3(u_{j-1}) = rho - (1+rho) u_m t = rho(1-t)
            d2 = (R - E) - (one + R - E) * ul
            d1l = (R - E) - (one + R - 2 * E) * ul
            d1h = (R - E) - (one + R - 2 * E) * uj
            frac = one / (one + E * (one / uj - one))         # u/(u+eta(1-u))
            br = T * pos(d3) + (T * pos(imax(d1l, d1h)) + (one - 2 * T) * pos(d2)) * iexp((one - G) * ilog(frac))
            base = one - I(al) * Kmax * ipow(uj, I(p))
            if not LO(base) > 0: raise Fail("1-alpha Kmax u^p>0 (j=%d)" % j)
            Rt = iexp((G - one) * ilog(base)) * br
            need(LO(L), HI(Rt), "Gc_%d" % j)
        # (Kc*) at x^(i) = x1 10^(e_i), e_i = -8 + 8 i / M, in the scaled form
        x1max = Kmax * I(sg) / I(ell)
        th_p = iexp(ilog(theta) / I(p))                     # theta^(1/p)
        q = E * (one - x1max) * (one - th_p)
        if not LO(q) > 0: raise Fail("q1>0")
        P = T * ((one - G) * pos(E * E - R) * iexp((G - 2) * ilog(q)) + G * pos(2 * E - one - R) * iexp((G - one) * ilog(q)))
        cB = G * iexp(G * logR) * iexp((G - one) * ilog(I(sg) / I(ell)))   # g rho^g (sigma/ell)^(g-1)
        eprev = None
        for i in range(M + 1):
            e = I(-8) + I(8 * i) / I(M)
            ten_e = iexp(e * LOG10)
            r = th_p * iexp(e * LOG10 / I(p))
            if not HI(r) < 1: raise Fail("r_%d<1" % i)
            z = R * x1max * ten_e + r
            k3 = T * (one - G) * R * iexp((G - 2) * ilog(z))
            k2 = (one - 2 * T) * (one - G) * R * iexp((G - 2) * ilog(z + E))
            omr = iexp((G - one) * ilog(one - r))
            if i == 0:
                B0 = cB * iexp((G - one) * e * LOG10) * omr
                need(LO(k3), HI(B0), "Kc*_0a")
                need(LO(k3 + k2), HI(B0 + P), "Kc*_0b")      # k3 - B + k2 > P  <=  k3 + k2 > B + P
            else:
                Bup = cB * iexp((G - one) * eprev * LOG10) * omr
                need(LO(k3 + k2), HI(Bup + P), "Kc*_%d" % i)
            eprev = e
    except Fail as f:
        return "unresolved", str(f), None
    except AssertionError as f:
        return "unresolved", "assert " + str(f), None
    mm = min(margins, key=lambda t: t[1])
    mc = min((m for m in margins if m[0].startswith(("Gc", "Kc", "Xs"))), key=lambda t: t[1])
    return "proved", "ok", (mm[0], mm[1], mc[0], mc[1], len(margins))
class Fail(Exception):
    pass
