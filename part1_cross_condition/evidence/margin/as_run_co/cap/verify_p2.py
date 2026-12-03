"""v2 (29 Nov): strict G > 0; Lambda test only where gamma >= 1/2; C-term infimum valid for gamma < 1/2.
v1 as run for thm:cap is in v1_as_run/.
Prototype of the P2 fallback (cap/PLAN.md) on one parameter box, rigorous float64 intervals from verify_p1.

P2(p, s):  R'(s) >= 0  or  R(s) <= 0  or  X(x, y; C = R(s)) > 0  for all (x, y) in (0,1]^2 with min(x, y) <= s.
(The verifier actually certifies "P1 or P2": a 7-D box also counts as certified if Lambda_x > 0 on its 5-D projection,
since then X > 0 on all of {min <= s} by Proposition prop:crossref.)

The set {min(x,y) <= s} is covered exactly by two charts with w in [0,1]:
    chart 'y':  y = s w, x in [0, 1];        chart 'x':  x = s w, y in [0, 1].
(X is not symmetric in x and y because Q2 is not.)  So P2 on a parameter box is a 7-D statement over
(gamma, tau, eta, u, z, t, w), t the free coordinate.  A 7-D sub-box is certified if, on its 5-D projection,
G >= 0 or F <= 0 (as in P1), or if inf X/(S gamma) > 0 with C replaced by max(inf R, 0) (X is increasing in C,
and if R(s) <= 0 at some point P2 holds there anyway).  X/(S gamma) is evaluated in the factored form
    C gamma rho^gamma (xy)^(gamma-1) + sum_i w_i Q_i^(gamma-2) [ (gamma-1) dxQ_i dyQ_i + Q_i dxyQ_i ],
so the positive blow-ups at Q_i -> 0 and xy -> 0 are kept as +inf upper bounds, not lost.
The point (x, y) = (0, 0) etc. are included (closed boxes); inf arithmetic there is handled conservatively
(a NaN anywhere means "not certified").

Run: <venv>/bin/python -I verify_p2.py NAME g0 g1 t0 t1 e0 e1 u0 u1 z0 z1 MODE [--maxdepth D] [--maxboxes N]
(MODE log: z = log10 delta; lin: z = delta.)
"""
import sys, os, time, argparse
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_p1 import FI, FloatBackend as B, params, FG, Lam
import verify_p1 as V1

def X_lower(g, tau, eta, rho, s, F, x, y, ax, ay):
    # ax, ay enclose 1-x, 1-y; they are passed separately so that Q3 = rho xy + ax ay stays tight near x = 1 or y = 1
    """Interval of X/(S gamma) with C = max(R_lo, 0); R = s^(1-2g) rho^(-g) F."""
    # at s = 0 the factor s^(1-2g) is +inf; the enclosure then has +inf upper bound and the lower bound stays valid
    # C rho^gamma = s^(1-2g) F exactly (R = s^(1-2g) rho^(-g) F), so rho^(-g) rho^g is cancelled symbolically, not
    # in interval arithmetic (that product would widen badly).  X is increasing in C, and C <= 0 means R(s) <= 0.
    # s^(1-2g) is non-increasing in s (1-2g <= 0), so its infimum is at sup s; using the point s.hi avoids 0 * inf
    # when s touches 0.  Only the lower bound of Crg is used below (and only when inf F > 0).
    # v2: for gamma < 1/2 the exponent 1-2g is positive and the infimum is at inf s instead.  For each fixed g,
    # s^(1-2g) is monotone in s, so inf over the box is min(inf at s.lo, inf at s.hi); at s.lo = 0 the value is 0 when
    # some g < 1/2 (a valid lower bound) and is not needed otherwise (then the infimum is at s.hi).
    c_hi = B.exp((1 - 2*g)*B.log(FI(s.hi, s.hi))).lo
    slo_pos = s.lo > 0
    c_lo = B.exp((1 - 2*g)*B.log(FI(np.where(slo_pos, s.lo, 1.0), np.where(slo_pos, s.lo, 1.0)))).lo
    c_lo = np.where(slo_pos, c_lo, np.where(g.lo < 0.5, 0.0, np.inf))
    with np.errstate(invalid='ignore'):
        c_inf = np.where(np.isnan(c_hi) | np.isnan(c_lo), 0.0, np.minimum(c_hi, c_lo))
    Crg = FI(np.maximum(c_inf, 0.0), np.full_like(s.hi, np.inf))*FI(np.maximum(F.lo, 0.0), np.full_like(F.lo, np.inf))
    xy = x*y
    # lower bound of the C term: 0 if inf Crg <= 0; else inf Crg * inf g * inf (xy)^(g-1), the last attained at
    # sup xy since g - 1 < 0.  (Avoids 0 * inf = NaN when xy touches 0.)
    pxy = B.exp((g - 1)*B.log(FI(xy.hi, xy.hi))).lo
    with np.errstate(all='ignore'):
        cl = np.where(Crg.lo > 0, V1._dn(V1._dn(Crg.lo*g.lo)*pxy), 0.0)
    cl = np.where(np.isnan(cl), 0.0, np.maximum(cl, 0.0))
    out = FI(cl, np.full_like(cl, np.inf))
    Q3 = rho*xy + ax*ay; Q2 = Q3 + eta*(ax*y); Q1 = Q2 + eta*(x*ay)
    # Exact identity (polynomial; cf. Lemma lem:coop):  Q_k c_k - dxQ_k dyQ_k = varrho_k  with
    #   c = (1+rho-2eta, 1+rho-eta, 1+rho),  varrho = (rho-eta^2, rho, rho).
    # Hence each term w_k Q^(g-2)[(g-1) dxQ dyQ + Q c] equals w_k f(Q) with f(Q) = kappa varrho Q^(g-2) + g c Q^(g-1).
    # No derivative of Q appears any more, so there is no Q-P dependency to lose.
    kap = 1 - g
    for wi, Q, c, vr in ((tau, Q1, rho + 1 - 2*eta, rho - eta*eta),
                         (1 - 2*tau, Q2, rho + 1 - eta, rho),
                         (tau, Q3, rho + 1, rho)):
        fl = f_lower(Q, kap*vr, g*c, g).lo
        wv = FI.c(wi)
        with np.errstate(all='ignore'):
            tl = np.where(fl >= 0, V1._dn(wv.lo*fl), V1._dn(wv.hi*fl))   # w >= 0: worst weight per sign (w = 0 allowed)
        tl = np.where(np.isnan(tl), -np.inf, tl)
        out = FI(V1._dn(out.lo + tl), np.full_like(tl, np.inf))
    return out

def f_lower(Q, A, Bc, g):
    """Lower bound, as an interval [lo, +inf], of f(Q) = A Q^(g-2) + Bc Q^(g-1) over the box.
    f is increasing in A (coefficient Q^(g-2) > 0) and in Bc (coefficient Q^(g-1) > 0), so take A = inf A, Bc = inf Bc.
    For fixed g, f'(Q) = Q^(g-3)[(g-2) A + (g-1) Bc Q] has at most one zero Q* = (2-g) A / ((g-1) Bc), so
    min over [Qlo, Qhi] is at Qlo, Qhi or Q*; each is evaluated with g as an interval, covering every g in the box.
    When A, Bc >= 0 (the Q2 and Q3 terms) f is decreasing and the minimum is f(Qhi)."""
    a = _pt(A.lo); bc = _pt(Bc.lo)
    Qlo = np.maximum(Q.lo, 0.0); Qhi = np.maximum(Q.hi, 1e-300)
    def f(Qi):
        L = B.log(Qi)
        return a*B.exp((g - 2)*L) + bc*B.exp((g - 1)*L)
    with np.errstate(all='ignore'):
        v_hi = f(_pt(Qhi)).lo
        v_lo = f(_pt(np.where(Qlo > 0, Qlo, 1.0))).lo
        # Q -> 0+: f ~ A Q^(g-2) -> sign(A) inf (A = 0: f ~ Bc Q^(g-1) -> sign(Bc) inf, or 0)
        lim0 = np.where(a.lo > 0, 1e300, np.where(a.lo < 0, -np.inf, np.where(bc.lo >= 0, 0.0, -np.inf)))
        v_lo = np.where(Qlo > 0, v_lo, lim0)
        # critical point: Q* = (2-g) A / ((g-1) Bc) = -(2-g) A / (kappa Bc), an interval since g is
        num = (2 - g)*a
        den = (g - 1)*bc
        ok = (den.lo > 0) | (den.hi < 0)
        qs = num/FI(np.where(den.lo > 0, den.lo, 1.0), np.where(den.lo > 0, den.hi, 1.0))
        qn = (-num)/FI(np.where(den.hi < 0, -den.hi, 1.0), np.where(den.hi < 0, -den.lo, 1.0))
        qsl = np.where(den.lo > 0, qs.lo, qn.lo); qsh = np.where(den.lo > 0, qs.hi, qn.hi)
        il = np.maximum(qsl, np.maximum(Qlo, 1e-300)); ih = np.minimum(qsh, Qhi)
        has = ok & (il <= ih)
        v_s = f(FI(np.where(has, il, 1.0), np.where(has, ih, 1.0))).lo
        # if den straddles 0 the critical point can be anywhere: fall back to f over the whole Q range
        v_all = f(FI(np.maximum(Qlo, 1e-300), Qhi)).lo
    v_s = np.where(has, v_s, np.inf)
    v_s = np.where(ok, v_s, np.where(Qlo > 0, v_all, -np.inf))
    lo = np.minimum(np.minimum(v_hi, v_lo), v_s)
    lo = np.where(np.isnan(lo), -np.inf, lo)
    return FI(lo, np.full_like(lo, np.inf))

def _pt(v):
    return FI(v, v)

def _h(Q, k, d, P):
    """Interval of h(Q) = Q^(-k-1) (Q d - k P) for interval arguments (Q > 0)."""
    return B.exp(-((k + 1)*B.log(Q)))*(Q*d - k*P)

def term_lower(Q, P, dxy, g):
    """Lower bound (as an interval [lo, +inf]) of  Q^(g-2) [ (g-1) P + Q dxy ]  =  h(Q)  with k = 1-g, over the box.
    Q and P = dxQ dyQ are treated as independent (valid, since this enlarges the set).  h is increasing in d (coefficient
    Q^-k > 0) and decreasing in P (coefficient -k Q^(-k-1) < 0), so take d = inf dxy and P = sup P.  As a function of Q,
    h'(Q) = k Q^(-k-2) ((k+1) P - d Q) has at most one zero, Q* = (k+1) P / d, so min over [Qlo, Qhi] is attained at Qlo,
    Qhi or Q*; each is evaluated in interval arithmetic with k as an interval, which covers every k in the box."""
    k = 1 - g
    d = _pt(dxy.lo); Ph = _pt(P.hi)
    Qlo = np.maximum(Q.lo, 0.0); Qhi = Q.hi
    big = 1e300
    # value at Qhi (Qhi > 0 always here)
    v_hi = _h(_pt(np.maximum(Qhi, 1e-300)), k, d, Ph).lo
    # value at Qlo; if Qlo == 0 use the limit Q -> 0+: +inf if P < 0, -inf if P > 0, sign(d) * inf if P == 0
    with np.errstate(all='ignore'):
        v_lo = _h(_pt(np.where(Qlo > 0, Qlo, 1.0)), k, d, Ph).lo
    lim0 = np.where(Ph.hi < 0, big, np.where(Ph.lo > 0, -np.inf, np.where(d.lo > 0, big, -np.inf)))
    v_lo = np.where(Qlo > 0, v_lo, lim0)
    # interior critical point Q* = (k+1) P / d, only if P/d > 0; evaluate h over [Q*] intersected with [Qlo, Qhi]
    with np.errstate(all='ignore'):
        num = (k + 1)*Ph
        dd = d.lo
        # [Q*] = num / d, with d a point; division by a negative point flips the interval
        qa = np.where(dd != 0, num.lo/np.where(dd != 0, dd, 1.0), np.nan)
        qb = np.where(dd != 0, num.hi/np.where(dd != 0, dd, 1.0), np.nan)
        qsl = V1._dn(np.minimum(qa, qb)); qsh = V1._up(np.maximum(qa, qb))
        il = np.maximum(qsl, np.maximum(Qlo, 1e-300)); ih = np.minimum(qsh, Qhi)
        has = (dd != 0) & (il <= ih)
        v_s = _h(FI(np.where(has, il, 1.0), np.where(has, ih, 1.0)), k, d, Ph).lo
    v_s = np.where(has, v_s, np.inf)
    lo = np.minimum(np.minimum(v_hi, v_lo), v_s)
    lo = np.where(np.isnan(lo), -np.inf, lo)
    return FI(lo, np.full_like(lo, np.inf))

def evaluate(lo, hi, chart, mode='log', free='lin'):
    V = [FI(lo[:, i], hi[:, i]) for i in range(7)]
    g, tau, eta, u, z, t, w = V
    rho, dl, s = params(B, g, tau, eta, u, z, mode)
    F, G = FG(B, g, tau, eta, rho, dl, s)
    sw = s*w
    sw = FI(np.maximum(sw.lo, 0.0), np.minimum(sw.hi, 1.0))
    asw = dl + s*(1 - w)                                   # = 1 - s w
    asw = FI(np.maximum(asw.lo, 0.0), np.minimum(asw.hi, 1.0))
    if free == 'lin':                                      # t is the free coordinate itself
        f, af = t, B.one_minus(t)
    else:                                                  # t encodes a = 1 - free: a = 10^t ('log') or a = t ('strip')
        af = B.exp(t*B.LN10) if free == 'log' else t
        af = B.clip01(af); f = B.one_minus(af)
    x, y, ax, ay = (f, sw, af, asw) if chart == 'y' else (sw, f, asw, af)
    X = X_lower(g, tau, eta, rho, s, F, x, y, ax, ay)
    L = Lam(B, g, tau, eta, rho, dl, s)
    code = np.zeros(len(lo), int)
    code[X.lo > 0] = 4
    code[(L.lo > 0) & (g.lo >= 0.5)] = 3                   # P1's cross-bound certificate (valid where R > 0, gamma >= 1/2)
    code[G.lo > 0] = 2                                     # v2: strict
    code[F.hi <= 0] = 1
    return code, X.lo

# ---- independent re-check with mpmath.iv (natural interval evaluation of the same exact-identity form) ----
from mpmath import iv as _iv
def mp_X_lo(lo, hi, chart, mode, free):
    MB = V1.MPBackend
    g, tau, eta, u, z, t, w = [_iv.mpf([float(a_), float(b_)]) for a_, b_ in zip(lo, hi)]
    rho, dl, s = V1.params(MB, g, tau, eta, u, z, mode)
    F, _ = V1.FG(MB, g, tau, eta, rho, dl, s, need_G=False)
    sw = s*w; sw = _iv.mpf([max(sw.a, 0), min(sw.b, 1)])
    asw = dl + s*(1 - w); asw = _iv.mpf([max(asw.a, 0), min(asw.b, 1)])
    if free == 'lin':
        f, af = t, MB.one_minus(t)
    else:
        af = MB.exp(t*MB.LN10) if free == 'log' else t
        af = MB.clip01(af); f = MB.one_minus(af)
    x, y, ax, ay = (f, sw, af, asw) if chart == 'y' else (sw, f, asw, af)
    # C rho^g = s^(1-2g) F >= 0 is used only through a lower bound.  s^(1-2g) and (xy)^(g-1) are decreasing in s and xy
    # (negative exponents), so their infima are attained at sup s and sup xy; this also covers s = 0 or xy = 0.
    if F.a > 0:
        c1 = _iv.exp((1 - 2*g)*_iv.log(_iv.mpf(s.b))).a
        c0 = (_iv.exp((1 - 2*g)*_iv.log(_iv.mpf(s.a))).a if s.a > 0 else (0 if g.a < 0.5 else c1))
        Crg = min(c0, c1)*F.a                                                  # v2: monotone in s for each g
        out = _iv.mpf(Crg)*g*_iv.mpf(_iv.exp((g - 1)*_iv.log(_iv.mpf((x*y).b))).a)
    else:
        out = _iv.mpf(0)
    Q3 = rho*x*y + ax*ay; Q2 = Q3 + eta*(ax*y); Q1 = Q2 + eta*(x*ay); kap = 1 - g
    tot = out.a
    from mpmath import mpf as _mpf
    for wi, Q, c, vr in ((tau, Q1, rho + 1 - 2*eta, rho - eta*eta), (1 - 2*tau, Q2, rho + 1 - eta, rho), (tau, Q3, rho + 1, rho)):
        fl = mp_f_lower(Q, kap*vr, g*c, g)
        if fl == -_iv.inf:
            return -_iv.inf
        term = (wi*_iv.mpf(fl)).a if fl >= 0 else (_iv.mpf(wi.b)*_iv.mpf(fl)).a   # w >= 0: worst weight per sign
        tot = (_iv.mpf(tot) + term).a                                              # keep a rigorous lower endpoint
    return tot

def mp_f_lower(Q, A, Bc, g):
    """mpmath.iv version of f_lower (same case analysis, independent arithmetic). Returns a lower bound (mpf or -inf)."""
    from mpmath import mpf, inf
    a = _iv.mpf(A.a); bc = _iv.mpf(Bc.a)
    qa = max(Q.a, 0); qb = Q.b
    def f(q):
        L = _iv.log(q)
        return (a*_iv.exp((g - 2)*L) + bc*_iv.exp((g - 1)*L)).a
    vals = [f(_iv.mpf(qb))]
    if qa > 0: vals.append(f(_iv.mpf(qa)))
    else: vals.append(mpf('1e300') if a.a > 0 else (-inf if a.a < 0 else (0 if bc.a >= 0 else -inf)))
    den = (g - 1)*bc
    if den.a > 0 or den.b < 0:
        qs = ((2 - g)*a)/den
        il = max(qs.a, qa, mpf('1e-300')); ih = min(qs.b, qb)
        if il <= ih: vals.append(f(_iv.mpf([il, ih])))
    else:
        vals.append(f(_iv.mpf([max(qa, mpf('1e-300')), qb])) if qa > 0 else -inf)
    return min(vals)

def mp_check_leaf(lo, hi, code, chart, mode, free, scale, maxd=10):
    """Returns (certified_without_split, number_of_failed_subboxes)."""
    stack = [(np.array(lo), np.array(hi), 0)]; first = True; nfail = 0; nosplit = False
    while stack:
        l, h, d = stack.pop()
        try:
            if code in (1, 2, 3):
                ok = V1.mp_test(l[:5], h[:5], mode, order=(code,)) == code
            else:
                ok = mp_X_lo(l, h, chart, mode, free) > 0
        except (ValueError, ZeroDivisionError):
            ok = False
        if ok:
            if first: nosplit = True
            first = False; continue
        first = False
        if d >= maxd: nfail += 1; continue
        k = int(np.argmax((h - l)/scale)); m = 0.5*(l[k] + h[k])
        h1 = h.copy(); h1[k] = m; l2 = l.copy(); l2[k] = m
        stack += [(l, h1, d + 1), (l2, h, d + 1)]
    return nosplit, nfail

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name'); ap.add_argument('box', nargs=10, type=float); ap.add_argument('mode', choices=['log', 'lin'])
    ap.add_argument('--maxdepth', type=int, default=120); ap.add_argument('--maxboxes', type=int, default=3000000)
    ap.add_argument('--free', choices=['lin', 'log', 'strip'], default='lin',
                    help="free coordinate: lin t=free in [0,1]; log t=log10(1-free) in [T0,0]; strip t=1-free in [0,10^T0]")
    ap.add_argument('--T0', type=float, default=-8.0)
    ap.add_argument('--smart', action='store_true', help='choose split coordinate by sensitivity of the X bound')
    ap.add_argument('--mpsample', type=int, default=500, help='certified leaves re-checked with mpmath.iv per chart')
    a = ap.parse_args()
    lo5 = np.array(a.box[0::2]); hi5 = np.array(a.box[1::2])
    tl, th = {'lin': (0.0, 1.0), 'log': (a.T0, 0.0), 'strip': (0.0, 10**a.T0)}[a.free]
    lo0 = np.concatenate([lo5, [tl, 0.0]]); hi0 = np.concatenate([hi5, [th, 1.0]])
    scale = np.array([0.05, 0.05, 0.05, 1.0, 1.0 if a.mode == 'log' else 1e-3, {'lin': 0.25, 'log': 2.0, 'strip': 10**a.T0}[a.free], 0.25])
    outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runs'); os.makedirs(outdir, exist_ok=True)
    logf = open(os.path.join(outdir, a.name + '.log'), 'w')
    def log(m):
        print(m, flush=True); logf.write(m + '\n'); logf.flush()
    log(f"P2 run {a.name}: box lo={lo0.tolist()} hi={hi0.tolist()} delta-mode={a.mode} free-coordinate={a.free}")
    t0 = time.time(); tot_unc = 0.0; tot_ev = 0
    for chart in ('y', 'x'):
        lo = lo0[None].copy(); hi = hi0[None].copy(); ncert = np.zeros(5, int); nev = 0; CL, CH, CC = [], [], []
        for depth in range(a.maxdepth + 1):
            with np.errstate(all='ignore'):
                code, xl = evaluate(lo, hi, chart, a.mode, a.free)
            nev += len(lo)
            for c in (1, 2, 3, 4): ncert[c] += (code == c).sum()
            CL.append(lo[code > 0]); CH.append(hi[code > 0]); CC.append(code[code > 0])
            xl_open = xl[code == 0]
            lo, hi = lo[code == 0], hi[code == 0]
            if len(lo) == 0 or depth == a.maxdepth or nev + 2*len(lo) > a.maxboxes: break
            w = (hi - lo)/scale; k = np.argmax(w, 1); r = np.arange(len(lo)); 
            if a.smart and len(lo):
                # choose the split coordinate by sensitivity: X lower bound with coordinate j collapsed to its midpoint;
                # split the coordinate whose collapse raises the bound most (ties/NaN fall back to the scaled width).
                gains = np.full((len(lo), 7), -np.inf)
                with np.errstate(all='ignore'):
                    for j in range(7):
                        l2_, h2_ = lo.copy(), hi.copy(); m_ = 0.5*(lo[:, j] + hi[:, j]); l2_[:, j] = m_; h2_[:, j] = m_
                        _, xj = evaluate(l2_, h2_, chart, a.mode, a.free)
                        gains[:, j] = np.where(np.isfinite(xj), xj, np.where(xj > 0, 1e300, -1e300))
                nev += 7*len(lo)
                base = np.where(np.isfinite(xl_open), xl_open, -1e300)
                best = np.argmax(gains, 1); improve = gains[r, best] > base + 1e-12
                k = np.where(improve & (w[r, best] > 1e-9*w.max(1)), best, k)
            mid = 0.5*(lo[r, k] + hi[r, k])
            l2, h1 = lo.copy(), hi.copy(); h1[r, k] = mid; l2[r, k] = mid
            lo = np.concatenate([lo, l2]); hi = np.concatenate([h1, hi])
        uv = float(np.prod((hi - lo)/(hi0 - lo0), 1).sum()) if len(lo) else 0.0
        tot_unc += uv; tot_ev += nev
        log(f"  chart {chart}: {nev} evaluations, depth {depth}, certified by F<=0 {ncert[1]}, G>=0 {ncert[2]}, Lambda>0 {ncert[3]}, X>0 {ncert[4]}; "
            f"UNCERTIFIED {len(lo)} boxes, volume fraction {uv:.3e}")
        CL, CH, CC = np.concatenate(CL), np.concatenate(CH), np.concatenate(CC)
        np.savez(os.path.join(outdir, f"{a.name}_{chart}_uncert.npz"), UL=lo, UH=hi, lo0=lo0, hi0=hi0)
        if not os.environ.get('CAP_NOSAVE'):   # disk guard (30 Nov): certified leaves not saved
            np.savez(os.path.join(outdir, f"{a.name}_{chart}_cert.npz"), L=CL, H=CH, C=CC, lo0=lo0, hi0=hi0)
        if a.mpsample > 0 and len(CL):
            idx = np.random.default_rng(0).choice(len(CL), min(a.mpsample, len(CL)), replace=False)
            tm = time.time(); res = [mp_check_leaf(CL[i], CH[i], int(CC[i]), chart, a.mode, a.free, scale) for i in idx]
            nsame = sum(r_[0] for r_ in res); nfail = sum(r_[1] for r_ in res)
            nbad = sum(r_[1] > 0 for r_ in res)
            log(f"     mpmath.iv re-check of {len(idx)} random certified leaves: {nsame} certified without split, "
                f"{len(idx) - nsame - nbad} after splitting, {nbad} leaves NOT fully certified by mpmath "
                f"({nfail} sub-boxes at depth 10); {time.time()-tm:.1f}s")
        if len(lo):
            w = np.prod((hi - lo)/(hi0 - lo0), 1)
            for j, n in enumerate(['g', 'tau', 'eta', 'u', 'z', 't', 'w']):
                e = np.linspace(lo0[j], hi0[j], 5)
                log(f"     uncertified volume by {n}-quarter: " + ", ".join(f"{w[(lo[:, j] >= e[k]) & (lo[:, j] < e[k+1])].sum():.2e}" for k in range(4)))
            log("     hull of uncertified: " + "  ".join(f"{n}[{lo[:,j].min():.5g},{hi[:,j].max():.5g}]"
                for j, n in enumerate(['g', 'tau', 'eta', 'u', 'z', 't', 'w'])))
    log(f"P2 total: {tot_ev} evaluations, uncertified volume fraction (sum over both charts) {tot_unc:.3e}, {time.time()-t0:.1f}s")

if __name__ == '__main__':
    main()
