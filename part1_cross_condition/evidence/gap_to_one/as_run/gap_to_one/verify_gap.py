"""Verifier for the near region, for ALL kappa in (0, KM] at once (the boxes include kappa = 0).
Units: delta = kappa eta u, a = kappa eta al, b = kappa eta be, rho = kappa eta^2 om; everything divided by (kappa eta^2)^-kappa.
Statement: for 0 < kappa <= KM, 0 <= tau <= 1/2, 0 < eta <= 1, om > 0, (om >= 1/4 or u >= 1/4), max(al, be) >= u, om + al + be <= 4, f > 0:
    g > 0  or  W = xi + g > m kappa (m = --margin, default 0).                (g <= 0 at a saddle, so W > 0 gives xi >= W > 0.)
Box coordinates: (kappa, tau, eta, om, u, ep, v, p), S = al + be = u + ep, q = al be = v qm(u, ep), p = om/(om+kappa).
Here qm(u, ep) is the largest q allowed by max(al,be) >= u: u ep if ep <= u, and S^2/4 otherwise (v = 0 if qm = 0).
Tests on a box:
  5  empty or covered elsewhere: om <= 1/4 and u <= 1/4 (lem:nearK); om + S >= 4 (far lemma); or no kappa in the box has p = om/(om+kappa);
  2  g > 0;
  4  W/kappa > m, from W/kappa = W0/kappa + W1 with
     W0/kappa >= [tau (om/kappa + 2 ep/kappa)/((om+2u) z) + (1-2tau)/(kappa (om+u))], om/kappa = p/(1-p), and 1/kappa >= 1/sup kappa.
Every power Y^-kappa with Y bounded below enters W1 only through l(Y) = (1 - Y^-kappa)/kappa, with
  L - kappa L^2/2 e^(kappa |L|) <= l(Y) <= L = ln Y,   l increasing in Y.
Run: python -I verify_gap.py NAME OUTDIR [--maxboxes N] [--margin M] [--km KM] [--save]"""
import sys, os, time, argparse
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cap'))
import verify_p1 as V1
from verify_p1 import FI, FloatBackend as FB
from mpmath import iv, mpf
iv.prec = 64
_oldlog = FB.log
def _log(x):
    r = _oldlog(x); nan = np.isnan(x.lo) | np.isnan(x.hi) | np.isnan(r.lo) | np.isnan(r.hi)
    return FI(np.where(nan, -np.inf, r.lo), np.where(nan, np.inf, r.hi))
FB.log = staticmethod(_log)
KM = 0.051; ZM = 4.0; SPOIL = 0.0
NM = ['kappa', 'tau', 'eta', 'om', 'u', 'ep', 'v', 'p']

class HF:                                                    # float64 intervals (arrays)
    lo = staticmethod(lambda x: FI(x.lo, x.lo)); hi = staticmethod(lambda x: FI(x.hi, x.hi))
    hull = staticmethod(lambda a, b: FI(a.lo, b.hi))         # [inf a, sup b]
    log = staticmethod(lambda x: FB.log(x)); exp = staticmethod(lambda x: FB.exp(x))
    max0 = staticmethod(lambda x: FI(np.maximum(x.lo, 0.0), np.maximum(x.hi, 0.0)))
    maxi = staticmethod(lambda a, b: FI(np.maximum(a.lo, b.lo), np.maximum(a.hi, b.hi)))
    mini = staticmethod(lambda a, b: FI(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi)))
    absv = staticmethod(lambda x: FI(np.zeros_like(x.lo), np.maximum(np.abs(x.lo), np.abs(x.hi))))
    num = staticmethod(lambda c, x: FI(np.full_like(x.lo, c), np.full_like(x.lo, c)))
    where = staticmethod(lambda cond, a, b: FI(np.where(cond, a.lo, b.lo), np.where(cond, a.hi, b.hi)))
    L = staticmethod(lambda x: x.lo); U = staticmethod(lambda x: x.hi)
    ok = staticmethod(lambda x: np.isfinite(x.lo) & np.isfinite(x.hi))

class HM:                                                    # mpmath.iv (scalars)
    lo = staticmethod(lambda x: iv.mpf(x.a)); hi = staticmethod(lambda x: iv.mpf(x.b))
    hull = staticmethod(lambda a, b: iv.mpf([a.a, b.b]))
    log = staticmethod(lambda x: iv.log(x) if x.a > 0 else (_ for _ in ()).throw(ValueError()))
    exp = staticmethod(lambda x: iv.exp(x))
    max0 = staticmethod(lambda x: iv.mpf([max(x.a, 0), max(x.b, 0)]))
    maxi = staticmethod(lambda a, b: iv.mpf([max(a.a, b.a), max(a.b, b.b)]))
    mini = staticmethod(lambda a, b: iv.mpf([min(a.a, b.a), min(a.b, b.b)]))
    absv = staticmethod(lambda x: iv.mpf([0, max(abs(x.a), abs(x.b))]))
    num = staticmethod(lambda c, x: iv.mpf(c))
    where = staticmethod(lambda cond, a, b: a if cond else b)
    L = staticmethod(lambda x: x.a); U = staticmethod(lambda x: x.b)
    ok = staticmethod(lambda x: True)

def tests(H, V):
    """Returns (empty, g lower bound, W/kappa lower bound)."""
    k, tau, eta, om, u, ep, v, p = V
    one = H.num(1.0, k); kh = H.hi(k)
    S = u + ep; z = om + S
    r4 = (H.U(om) <= 0.25) & (H.U(u) <= 0.25)
    # p = om/(om+kappa) for some kappa in the box: p (om + kappa) = om must be possible
    d = p*(om + k) - om
    empty = r4 | (H.L(z) >= ZM) | (H.L(d) > 0) | (H.U(d) < 0)
    s = H.max0(1 - k*eta*u); rho = k*eta*eta*om; g_ = 1 - k; th = H.max0(1 - 2*tau); pm = H.max0(1 - p)
    c1 = rho + (1 - 2*eta); c2 = rho + H.max0(1 - eta)
    A0 = om + 2*u; a1 = u*(u*(1 - 2*eta) - eta*om*(1 + s)); A = A0 + k*a1
    Q0 = om + u; q1 = u*(u*(1 - eta) - eta*om*(1 + s)); Q = Q0 + k*q1
    mu = u*(1 - 2*eta) - eta*om*s; M1 = 1 + k*mu; al1 = 2*u*(1 - 2*eta) - 2*(eta*om*s)
    nu = u*(1 - eta) - eta*om*s; V_ = 1 + k*nu; b1 = 2*u*(1 - eta) - 2*(eta*om*s)
    pw = lambda Y: H.exp(-(k*H.log(Y)))
    Ap, Qp = pw(A), pw(Q)
    # upper bound of B^-kappa, B = om s^2 + kappa u^2 (< 1/e-type monotonicity is checked): B >= om s^2 and B >= kappa u^2
    oms2 = H.lo(om)*H.lo(s)*H.lo(s); u2 = H.mini(H.lo(u)*H.lo(u), one)
    tiny = H.num(1e-290, k)
    b_om = H.exp(-(kh*H.log(H.maxi(H.mini(oms2, one), tiny))))
    # B >= kappa c with c = min(inf u^2, 1).  kappa -> (kappa c)^-kappa is increasing while kappa c <= 1/e, true since c <= 1, kappa <= 0.051
    b_ku = H.exp(-(kh*H.log(H.maxi(H.mini(kh*u2, one), tiny))))
    Bup = H.mini(H.hi(b_om), H.hi(b_ku))
    Bhi = om*s*s + k*u*u
    Blo = H.lo(H.exp(-(kh*H.log(H.maxi(H.hi(Bhi), one)))))    # B^-kappa >= max(sup B, 1)^-sup kappa
    Bp = H.hull(Blo, Bup)
    # ---- g ----
    um = u - eta*om*s
    f_up = tau*(M1*Ap + k*H.max0(um)*Bup) + th*(V_*Qp)
    Au = 2 + k*al1; Qu = 1 + k*b1
    mfu = tau*(M1*Au*Ap/A - c1*Ap - (1 + rho)*Bup) + th*(V_*Qu*Qp/Q - c2*Qp)
    glow = s*mfu - eta*H.hi(f_up)
    # (g = -eta (1-2k) f + s(-f_u/kappa); f > 0 where used: -eta(1-2k) f >= -eta max(f_up, 0))
    glow = s*mfu - eta*H.max0(H.hi(f_up))
    # ---- W/kappa ----
    # qm(u, ep) = u ep if ep <= u, else (u+ep)^2/4: ONE function of the point, so v = q/qm is a global coordinate.
    # u ep <= qm <= (u+ep)^2/4 always, so a box that straddles ep = u uses the hull of the two.
    qa, qb = u*ep, S*S*0.25
    qm = H.where(H.U(ep) <= H.L(u), qa, H.where(H.L(ep) >= H.U(u), qb, H.hull(qa, qb)))
    q = v*qm
    def ell(Y):
        Ll = H.log(H.lo(Y)); Lh = H.log(H.hi(Y)); a = H.hi(H.absv(Ll))
        low = Ll - kh*a*a*0.5*H.exp(kh*a)
        return H.hull(low, Lh)
    e = eta*S - k*eta*eta*q; z1 = q*(1 - 2*eta) - om*e; Z1 = z + k*z1
    lA, lQ, lZ = ell(A), ell(Q), ell(Z1)
    n1 = s*M1*al1 + 2*(mu - eta*u*M1); N1 = 2 + k*n1
    n2 = s*V_*b1 + (nu - eta*u*V_); N2 = 1 + k*n2
    T1 = c1*(eta*u - 1 - g_*lZ + s*lA) + n1/A - 2*(a1/(A*A0)) - N1/A*lA + om/Z1 + z1/(Z1*z) + (1 - k*om)*lZ/Z1
    T2 = c2*(eta*u - 1 - g_*lZ + s*lQ) + n2/Q - q1/(Q*Q0) - N2/Q*lQ
    num = p*s*s + pm*u*u; den = p*s + pm*q                   # B and Zbar divided by (om + kappa)
    sl = H.lo(s)
    pl = H.lo(p); qh = H.hi(q)
    rat = H.hull(H.where(H.L(p) > 0, pl/(H.maxi(pl, tiny)*H.hi(s) + H.max0(1 - pl)*qh), 0*one), one/sl)   # om/Zbar, increasing in p, <= 1/s
    lnr = H.log(H.maxi(H.lo(num), tiny)) - H.log(H.maxi(H.hi(den), tiny))      # lower bound of ln(B/Zbar) is its lower endpoint
    lnr = H.lo(lnr)
    coef = g_*(1 + rho) + k*rat
    ln_hull = coef*lnr                                       # coef > 0, so coef*ln r >= coef*lnr
    frac = H.where(H.L(num) > 0, 2*s*pm*um_sq(H, um)/H.maxi(num, tiny), 0*one)
    b = (1 + rho)*(eta*u - 1) + H.lo(rat) + H.lo(ln_hull) + H.max0(H.lo(frac))
    T3 = H.lo(Bp*H.lo(b))
    neg = H.max0(eta*om - u)
    fa = M1*Ap - H.where(H.U(neg) > 0, k*neg*Bup, 0*one); fb = V_*Qp
    cf = eta*(1 + (1 - k)*(1 - 2*k)*(eta*u))
    W1a, W1b = T1 + T3 + cf*fa, T2 + cf*fb
    ok_ = H.maxi(H.lo(om)/kh, pl/H.maxi(H.max0(1 - pl), tiny))
    ok_ = H.lo(ok_)                                          # lower bound of om/kappa
    w0a = H.lo((H.lo(ok_) + 2*H.lo(ep)/kh)/H.hi(A0*z))
    w0b = H.lo(one/(kh*H.hi(Q0)))
    W = tau*(H.lo(w0a) + W1a) + th*(H.lo(w0b) + W1b)
    return empty, glow, W

def um_sq(H, x):
    a = H.maxi(H.max0(H.lo(x)), H.max0(-H.hi(x)))            # distance of the interval from 0 (lower bound of |x|)
    return H.lo(a)*H.lo(a)

def evaluate(lo, hi):
    V = [FI(lo[:, i], hi[:, i]) for i in range(8)]
    with np.errstate(all='ignore'): empty, g, W = tests(HF, V)
    code = np.zeros(len(lo), int)
    Wl = V1._dn(W.lo - SPOIL) if SPOIL else W.lo
    code[Wl > 0] = 4; code[g.lo > 0] = 2; code[empty] = 5
    fix = lambda a: np.nan_to_num(a, nan=-1e300, neginf=-1e300, posinf=1e300)
    return code, fix(Wl), fix(g.lo)

def mp_one(l, h, code):
    V = [iv.mpf([float(a), float(b)]) for a, b in zip(l, h)]
    if code == 5:
        k, om, u, ep, p = V[0], V[3], V[4], V[5], V[7]; d = p*(om + k) - om
        return (om.b <= 0.25 and u.b <= 0.25) or (om + u + ep).a >= ZM or d.a > 0 or d.b < 0
    _, g, W = tests(HM, V)
    return g.a > 0 if code == 2 else (W - SPOIL).a > 0

def mp_check(l0, h0, code, maxd=14):
    st = [(l0, h0, 0)]; sc = np.array([0.1, .5, 1, ZM, ZM, ZM, 1, 1])
    while st:
        l, h, d = st.pop()
        try: ok = mp_one(l, h, code)
        except (ValueError, ZeroDivisionError): ok = False
        if ok: continue
        if d >= maxd: return False
        j = int(np.argmax((h - l)/sc)); m = 0.5*(l[j] + h[j]); h1 = h.copy(); h1[j] = m; l2 = l.copy(); l2[j] = m
        st += [(l, h1, d + 1), (l2, h, d + 1)]
    return True

def main():
    global SPOIL, KM
    ap = argparse.ArgumentParser(); ap.add_argument('name'); ap.add_argument('outdir'); ap.add_argument('--maxboxes', type=int, default=20000000)
    ap.add_argument('--margin', type=float, default=0.0); ap.add_argument('--km', type=float, default=KM); ap.add_argument('--batch', type=int, default=20000)
    ap.add_argument('--save', action='store_true')
    a = ap.parse_args(); SPOIL = a.margin; KM = a.km; assert 0 < KM <= 0.051
    lo0 = np.array([0., 0., 0., 0., 0., 0., 0., 0.]); hi0 = np.array([KM, .5, 1., ZM, ZM, ZM, 1., 1.])
    os.makedirs(a.outdir, exist_ok=True); lf = open(os.path.join(a.outdir, a.name + '.log'), 'w')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    log(f"GAP run {a.name}: box lo={lo0.tolist()} hi={hi0.tolist()} maxboxes={a.maxboxes} margin={SPOIL}")
    T = time.time(); st = [(lo0[None], hi0[None], np.zeros(1, int))]; nev = 0; nc = np.zeros(6, int); dm = 0; OL, OH = [], []; LV = []
    while st:
        lo, hi, dep = st.pop()
        if nev + 9*len(lo) > a.maxboxes:
            for l, h, _ in st + [(lo, hi, dep)]: OL.append(l); OH.append(h)
            break
        code, W, g = evaluate(lo, hi); nev += len(lo); dm = max(dm, int(dep.max())); nc += np.bincount(code, minlength=6)
        ok = code > 0
        if a.save: LV.append((lo[ok], hi[ok], code[ok]))
        lo, hi, dep, W, g = lo[~ok], hi[~ok], dep[~ok], W[~ok], g[~ok]
        sk = dep >= 150
        if sk.any(): OL.append(lo[sk]); OH.append(hi[sk]); lo, hi, dep, W, g = lo[~sk], hi[~sk], dep[~sk], W[~sk], g[~sk]
        if not len(lo): continue
        wd = (hi - lo)/(hi0 - lo0); r = np.arange(len(lo)); k = np.argmax(wd, 1); gn = np.empty((len(lo), 8)); gg = gn.copy()
        for j in range(8):
            l2, h2 = lo.copy(), hi.copy(); m = 0.5*(lo[:, j] + hi[:, j]); l2[:, j] = m; h2[:, j] = m
            _, gn[:, j], gg[:, j] = evaluate(l2, h2)
        nev += 8*len(lo); ev = dep % 3 == 0
        for sel, G, bs in ((ev, gg, g), (~ev, gn, W)):
            b = np.argmax(G, 1); use = sel & (G[r, b] > bs + 1e-9) & (wd[r, b] > 1e-4*wd.max(1)); k = np.where(use, b, k)
        mid = 0.5*(lo[r, k] + hi[r, k]); h1, l2 = hi.copy(), lo.copy(); h1[r, k] = mid; l2[r, k] = mid
        NL, NH, ND = np.concatenate([lo, l2]), np.concatenate([h1, hi]), np.concatenate([dep + 1]*2)
        for i in range(0, len(NL), a.batch): st.append((NL[i:i+a.batch], NH[i:i+a.batch], ND[i:i+a.batch]))
    OL = np.concatenate(OL) if OL else np.empty((0, 8)); OH = np.concatenate(OH) if OH else np.empty((0, 8))
    log(f"  {nev} evaluations, depth {dm}, certified: empty/elsewhere {nc[5]}, g>0 {nc[2]}, W>0 {nc[4]}; OPEN {len(OL)} boxes, "
        f"volume fraction {float(np.prod((OH-OL)/(hi0-lo0),1).sum()):.3e}, {time.time()-T:.1f}s")
    if len(OL): log("     hull of open: " + "  ".join(f"{n}[{OL[:,j].min():.4g},{OH[:,j].max():.4g}]" for j, n in enumerate(NM)))
    log(f"GAP VERDICT {'CERTIFIED' if len(OL) == 0 else 'NOT CERTIFIED'}: open boxes {len(OL)}")
    if a.save:
        np.savez(os.path.join(a.outdir, a.name + '_leaves.npz'), lo=np.concatenate([q[0] for q in LV]), hi=np.concatenate([q[1] for q in LV]), code=np.concatenate([q[2] for q in LV]))
if __name__ == '__main__': main()
