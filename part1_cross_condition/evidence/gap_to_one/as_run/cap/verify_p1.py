"""v2 (29 Nov): strict G > 0 test; Lambda test only where gamma >= 1/2.  v1 as run for thm:cap is in v1_as_run/.
Pilot verifier for the predicate P1 of cap/PLAN.md, by branch-and-bound with interval arithmetic.

P1(p, s):  R'(s) >= 0   or   R(s) <= 0   or   Lambda_x(1 - s; p) > 0,
with p = (gamma, tau, eta, rho), rho = tau*eta^2*10^(-u), delta = 1 - s.

Signs, not values.  With delta = 1 - s,
    R(s)  = s^(1-2g) rho^(-g) F(s),
    R'(s) = s^(-2g)  rho^(-g) G(s),      G = (1-2g) F + s F'(s),
and s^(..) rho^(-g) > 0, so  R <= 0  <=>  F <= 0  and  R' >= 0  <=>  G >= 0.  F and G are smooth on s in [0, 1]
(A, B, Q2d >= max(delta^2, rho s^2) > 0 for rho > 0), so the verifier can work on the closed range delta in [0, 1].
The test certifies a box if  sup F <= 0, or inf G >= 0, or inf Lambda_x > 0  on the whole box.
Lambda_x uses c_C^+ = max(0, c_C); that is legitimate only because the Lambda-branch is needed only where R(s) = C > 0,
so the C term of X is nonnegative.  (On boxes where F <= 0 is not certified, C = R(s) may be > 0, and the bound
gamma*C*rho^gamma*(xy)^-kappa >= gamma*max(0, c_C) holds whenever C > 0; where C <= 0 we have R(s) <= 0 and P1 holds.)

Two stages.
  Stage 1 (certification): vectorised float64 interval arithmetic.  +,-,*,/ are computed in IEEE round-to-nearest
     and then moved outward by one ulp (np.nextafter), which encloses the exact result.  exp and log do NOT use libm:
     they are evaluated from a Taylor series (exp, after exact range reduction by 2^k) and an atanh series (log, after
     exact frexp), with every operation outward-rounded and an explicit remainder bound added.  ln 2 and ln 10 are
     enclosed by comparison with 300-bit mpmath values.  Assumptions: IEEE-754 binary64 with round-to-nearest, no
     flush-to-zero, numpy ufuncs not fused (true for numpy on this machine).
  Stage 2 (independent cross-check): a random sample of the certified leaves (or all, with --mpall) is re-evaluated
     with mpmath.iv (outward-rounded multiprecision intervals, prec 64, mpmath's interval exp/log), as a check on the
     float implementation; it is not needed for the logic of the certificate.
  Every box, in both stages, is a box in the coordinates (gamma, tau, eta, u, z); the mapping to (rho, delta) is
  itself evaluated in interval arithmetic.

delta coordinate z:  mode 'log': delta = 10^z;  mode 'lin': delta = z.

Run:  <venv>/bin/python -I verify_p1.py NAME g0 g1 t0 t1 e0 e1 u0 u1 z0 z1 MODE [--maxdepth D] [--maxleaves N]
          [--workers W] [--mpsample K | --mpall]
"""
import sys, time, json, argparse, os
import numpy as np

# ----------------------------------------------------------------------------------------------------------------
# The formulas, written once against a backend B (float-vector intervals or mpmath.iv).
# ----------------------------------------------------------------------------------------------------------------

def params(B, g, tau, eta, u, z, mode):
    rho = tau*eta*eta*B.exp(-(u*B.LN10))
    dl = B.exp(z*B.LN10) if mode == 'log' else z
    dl = B.clip01(dl)
    s = B.one_minus(dl)
    return rho, dl, s

def FG(B, g, tau, eta, rho, dl, s, need_G=True):
    """F and G = (1-2g)F + s F'  (sign of R and of R')."""
    rs2 = rho*s*s; d2 = dl*dl; esd = eta*s*dl
    A = rs2 + d2 + 2*esd; Bq = rs2 + d2; Q = rs2 + d2 + esd
    m1 = eta*s - rho*s + (1 - eta)*dl; m3 = dl - rho*s; m2 = rho*s - dl - eta*s
    gm1 = g - 1
    Ag = B.exp(gm1*B.log(A)); Bg = B.exp(gm1*B.log(Bq)); Qg = B.exp(gm1*B.log(Q))
    w2 = 1 - 2*tau
    F = tau*(m1*Ag + m3*Bg) - w2*(Qg*m2)
    if not need_G:
        return F, None
    # derivatives in s (d delta/ds = -1)
    A1 = 2*(rho*s) - 2*dl + 2*(eta*(dl - s)); B1 = 2*(rho*s) - 2*dl; Q1 = 2*(rho*s) - 2*dl + eta*(dl - s)
    m1p = 2*eta - rho - 1; m3p = -1 - rho; m2p = rho + 1 - eta
    Fp = tau*(m1p*Ag + gm1*(m1*Ag*A1/A) + m3p*Bg + gm1*(m3*Bg*B1/Bq)) - w2*(m2p*Qg + gm1*(m2*Qg*Q1/Q))
    G = (1 - 2*g)*F + s*Fp
    return F, G

def Lam(B, g, tau, eta, rho, dl, s):
    kap = 1 - g; th = B.half - tau; w1 = tau
    # e_B = (rho s^2)^(-kappa) - 1 if delta < rho s, else 0.  Interval: decided where the box decides it, else hull.
    eB = B.eB(dl, rho, s, kap)
    cC = B.pos(tau*(eta - 2*rho - rho*eB) + 2*th*(eta - rho))
    beta = 1 + rho - 2*eta - kap*eta/(dl + rho/eta) - kap*(1 - eta)
    Er = B.exp(-(kap*B.log(rho/4)))
    # if the delta-interval touches 0, (eta delta/2)^-kappa is unbounded; E then lies in [1, sup (rho/4)^-kappa]
    E = B.minimum(B.exp(-(kap*B.log(eta*dl/2))), Er) if B.haspos(dl) else B.from1(Er)
    return g*cC + w1*(1 - kap) + 2*th*(1 - eta)*(1 - kap) + w1*B.minimum(beta, E*beta)

# ----------------------------------------------------------------------------------------------------------------
# Backend 1: vectorised float64 intervals (search only).
# ----------------------------------------------------------------------------------------------------------------
# Outward rounding of a correctly rounded (round-to-nearest) result r of one operation: the exact value lies within
# ulp(r)/2 <= |r| 2^-53 of r (or 2^-1075 if subnormal).  d = |r| 2^-52 + 2^-1074 >= ulp(r), and r - ulp(r) is a float,
# so by monotonicity of rounding fl(r - d) <= r - ulp(r) <= exact value; likewise upward.  (inf - inf gives NaN, which
# the tests treat as "not certified".)  Cheaper than np.nextafter, at the price of 2 ulps instead of 1.
_TINY = 5e-324
def _dn(x):
    return x - (np.abs(x)*2.220446049250313e-16 + _TINY)
def _up(x):
    return x + (np.abs(x)*2.220446049250313e-16 + _TINY)

class FI:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, float); self.hi = np.asarray(lo if hi is None else hi, float)
    @staticmethod
    def c(x):
        return x if isinstance(x, FI) else FI(x, x)
    def __add__(a, b):
        b = FI.c(b); return FI(_dn(a.lo + b.lo), _up(a.hi + b.hi))
    __radd__ = __add__
    def __neg__(a):
        return FI(-a.hi, -a.lo)
    def __sub__(a, b):
        b = FI.c(b); return FI(_dn(a.lo - b.hi), _up(a.hi - b.lo))
    def __rsub__(a, b):
        return FI.c(b) - a
    def __mul__(a, b):
        if not isinstance(b, FI):
            b = float(b)
            if b >= 0: return FI(_dn(a.lo*b), _up(a.hi*b))
            return FI(_dn(a.hi*b), _up(a.lo*b))
        p = np.stack([a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi])
        return FI(_dn(p.min(0)), _up(p.max(0)))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = FI.c(b)
        p = np.stack([a.lo/b.lo, a.lo/b.hi, a.hi/b.lo, a.hi/b.hi])
        bad = b.lo <= 0                  # never certified: whole line
        return FI(np.where(bad, -np.inf, _dn(p.min(0))), np.where(bad, np.inf, _up(p.max(0))))

def _encl(v):
    """Rigorous float enclosure [lo, hi] of an mpmath number v (exact comparison of mpf with float)."""
    import mpmath
    lo = float(v); hi = lo
    while mpmath.mpf(lo) > v: lo = float(np.nextafter(lo, -np.inf))
    while mpmath.mpf(hi) < v: hi = float(np.nextafter(hi, np.inf))
    return lo, hi

def _consts():
    import mpmath
    mpmath.mp.prec = 300
    c = {'ln2': _encl(mpmath.log(2)), 'ln10': _encl(mpmath.log(10))}
    mpmath.mp.prec = 53
    return c
_C = _consts()
_LN2 = FI(*_C['ln2'])

_EXP_N = 18          # Taylor degree; 0 <= q <= 0.36: remainder < 0.36^19/19! * e^0.36 < 2e-25
_EXP_REM = 2e-25
_LOG_J = 13          # atanh series; |t| <= 0.1716: remainder < 2|t|^29/(29(1-t^2)) < 1e-23
_LOG_REM = 1e-23

def _expsum(q, sg):
    """Partial Taylor sum of exp at float points 0 <= q <= 0.36, rounded down where sg = -1 and up where sg = +1
    (elementwise).  All terms are >= 0, so the sum rounded down is a lower bound for exp(q); rounded up plus
    _EXP_REM it is an upper bound."""
    rd = lambda x: x + sg*(np.abs(x)*2.220446049250313e-16 + _TINY)
    p = np.ones_like(q)
    for n in range(_EXP_N, 0, -1):
        p = rd(rd(rd(q*p)/n) + 1.0)
    return np.where(sg > 0, rd(p + _EXP_REM), p)

def _exp_pt1(x, up):
    """Directed (lower if up=False, upper if up=True) bound of exp at float points x."""
    x = np.asarray(x, float)
    fin = np.isfinite(x) & (np.abs(x) < 700)
    xx = np.where(fin, x, 0.0)
    k = np.round(xx/np.log(2.0))
    # r = x - k ln2, enclosed; we need a lower (resp. upper) bound of r, as exp is increasing
    kl = np.where(k >= 0, k*_LN2.lo, k*_LN2.hi); kh = np.where(k >= 0, k*_LN2.hi, k*_LN2.lo)
    kl = _dn(kl); kh = _up(kh)                      # k*ln2 in [kl, kh]  (k exact integer)
    r = _dn(xx - kh) if not up else _up(xx - kl)
    ok = fin & (np.abs(r) <= 0.36)
    q = np.abs(r)
    # exp(r) for r >= 0 directly; for r < 0 as 1/exp(-r) with the opposite rounding
    want = 1.0 if up else -1.0
    sg = np.where(r >= 0, want, -want)              # for r < 0 we need the opposite bound of exp(-r)
    e_q = _expsum(q, sg)
    v = np.where(r >= 0, e_q, (_up(1.0/e_q) if up else _dn(1.0/e_q)))
    v = np.ldexp(v, k.astype(int))                  # exact for |k| < 1010 (no subnormal results here: |x| < 700)
    if up:
        return np.where(ok, v, np.where(x < 700, np.where(np.isnan(x), np.nan, np.where(fin, np.inf, np.where(x < 0, 1e-300, np.inf))), np.inf))
    return np.where(ok, v, np.where(np.isnan(x), np.nan, np.where(x >= 700, 1e300, 0.0)))

def _exp_pt(x):
    return _exp_pt1(x, False), _exp_pt1(x, True)

def _log_pt1(x, up):
    """Directed bound of log at float points x (lower if up=False)."""
    x = np.asarray(x, float)
    good = (x >= 1e-300) & np.isfinite(x)
    xx = np.where(good, x, 1.0)
    m, e = np.frexp(xx); m = 2*m; e = e - 1
    big = m > 1.4142135623730951
    m = np.where(big, m/2, m); e = (np.where(big, e + 1, e)).astype(float)   # xx = m 2^e exactly, m in [0.7071, 1.4143]
    num = m - 1.0                                    # exact (Sterbenz)
    dlo = _dn(m + 1.0); dhi = _up(m + 1.0)
    # |t| = |num|/(m+1): directed bounds of |t|, then of S(t^2) = sum t^(2j)/(2j+1) (positive terms)
    an = np.abs(num)
    tlo = _dn(an/dhi); thi = _up(an/dlo)
    def S(tt, upw):
        rd = _up if upw else _dn
        t2 = rd(tt*tt)
        s = rd(1.0/(2*_LOG_J + 1)) if upw else _dn(1.0/(2*_LOG_J + 1))
        for j in range(_LOG_J - 1, -1, -1):
            c = rd(1.0/(2*j + 1)) if j > 0 else 1.0
            s = rd(c + rd(t2*s))
        return s
    # log m = sign(num) * 2|t| S(t^2), |error| <= _LOG_REM
    mag_lo = _dn(2*_dn(tlo*S(tlo, False))); mag_hi = _up(2*_up(thi*S(thi, True)) + _LOG_REM)
    mag_lo = np.maximum(_dn(mag_lo - _LOG_REM), 0.0)
    if up:
        lm = np.where(num >= 0, mag_hi, -mag_lo)
        el = np.where(e >= 0, e*_LN2.hi, e*_LN2.lo)
        v = _up(_up(el) + lm)
        return np.where(good, v, np.where(np.isnan(x), np.nan, np.where(x > 0, np.where(x < 1, -689.0, np.inf), -np.inf)))
    lm = np.where(num >= 0, mag_lo, -mag_hi)
    el = np.where(e >= 0, e*_LN2.lo, e*_LN2.hi)
    v = _dn(_dn(el) + lm)
    return np.where(good, v, np.where(np.isnan(x), np.nan, np.where(x > 0, np.where(x < 1, -np.inf, 700.0), -np.inf)))

def _log_pt(x):
    return _log_pt1(x, False), _log_pt1(x, True)

class FloatBackend:
    """Rigorous float64 interval backend: +,-,*,/ rounded outward by one ulp; exp/log from the series above."""
    LN10 = FI(*_C['ln10'])
    half = 0.5
    @staticmethod
    def exp(x):
        return FI(_exp_pt1(x.lo, False), _exp_pt1(x.hi, True))
    @staticmethod
    def log(x):
        lo = np.where(x.lo > 0, _log_pt1(np.where(x.lo > 0, x.lo, 1.0), False), -np.inf)
        return FI(lo, np.where(x.hi > 0, _log_pt1(np.where(x.hi > 0, x.hi, 1.0), True), -np.inf))
    @staticmethod
    def clip01(x):
        return FI(np.maximum(x.lo, 0.0), np.minimum(x.hi, 1.0))
    @staticmethod
    def one_minus(x):
        return FI(np.maximum(_dn(1 - x.hi), 0.0), np.minimum(_up(1 - x.lo), 1.0))
    @staticmethod
    def pos(x):
        return FI(np.maximum(x.lo, 0), np.maximum(x.hi, 0))
    @staticmethod
    def minimum(a, b):
        if a is None: return b
        return FI(np.minimum(a.lo, b.lo), np.minimum(a.hi, b.hi))
    @staticmethod
    def haspos(x):
        return bool(np.all(x.lo > 0))
    @staticmethod
    def from1(x):
        return FI(np.ones_like(x.hi), x.hi)
    @staticmethod
    def eB(dl, rho, s, kap):
        rs = rho*s
        surely = dl.hi < rs.lo           # delta < rho s on the whole box
        never = dl.lo >= rs.hi           # delta >= rho s on the whole box
        x = rs*s
        x = FI(np.maximum(x.lo, 1e-300), np.maximum(x.hi, 1e-300))   # only used where 'never' is false
        val = FloatBackend.exp(-(kap*FloatBackend.log(x))) - 1       # >= 0 since rho s^2 < 1
        lo = np.where(surely, val.lo, 0.0)
        hi = np.where(never, 0.0, val.hi)
        return FI(np.minimum(lo, hi), np.maximum(lo, hi))

# ----------------------------------------------------------------------------------------------------------------
# Backend 2: mpmath.iv (certification).
# ----------------------------------------------------------------------------------------------------------------
from mpmath import iv, mpf
iv.prec = 64

class MPBackend:
    LN10 = iv.log(10)
    half = iv.mpf(0.5)
    @staticmethod
    def exp(x): return iv.exp(x)
    @staticmethod
    def log(x):
        if not (x.a > 0): raise ValueError("log of nonpositive interval")
        return iv.log(x)
    @staticmethod
    def clip01(x):
        return iv.mpf([max(x.a, 0), min(x.b, 1)])
    @staticmethod
    def one_minus(x):
        y = 1 - x
        return iv.mpf([max(y.a, 0), min(y.b, 1)])
    @staticmethod
    def pos(x):
        return iv.mpf([max(x.a, 0), max(x.b, 0)])
    @staticmethod
    def minimum(a, b):
        if a is None: return b
        return iv.mpf([min(a.a, b.a), min(a.b, b.b)])
    @staticmethod
    def haspos(x):
        return x.a > 0
    @staticmethod
    def from1(x):
        return iv.mpf([1, x.b])
    @staticmethod
    def eB(dl, rho, s, kap):
        rs = rho*s
        if dl.a >= rs.b: return iv.mpf(0)                       # delta >= rho s on the whole box
        val = iv.exp(-(kap*MPBackend.log(rs*s))) - 1               # raises if rho s^2 touches 0: box not certified
        if dl.b < rs.a: return val                               # delta < rho s on the whole box
        return iv.mpf([0, max(val.b, 0)])                        # undecided: hull of {0, val}

# ----------------------------------------------------------------------------------------------------------------
# Tests on boxes.
# ----------------------------------------------------------------------------------------------------------------
NAMES = ['g', 'tau', 'eta', 'u', 'z']

def float_eval(lo, hi, mode):
    """lo, hi: (n,5) arrays.  Returns codes: 1 = R<=0 (F<=0), 2 = R'>=0 (G>=0), 3 = Lambda>0, 0 = none."""
    B = FloatBackend
    V = [FI(lo[:, i], hi[:, i]) for i in range(5)]
    rho, dl, s = params(B, *V, mode)
    L = Lam(B, V[0], V[1], V[2], rho, dl, s)
    F, G = FG(B, V[0], V[1], V[2], rho, dl, s)
    code = np.zeros(len(lo), int)
    code[G.lo > 0] = 2                   # v2: strict, so boxes certified this way contain no point with R' = 0 either
    code[F.hi <= 0] = 1
    code[(L.lo > 0) & (V[0].lo >= 0.5)] = 3   # v2: Lambda_x (Prop. prop:crossref) is valid only for gamma >= 1/2
    margins = np.stack([-F.hi, G.lo, L.lo], 1)
    return code, margins

def mp_box(lo, hi):
    return [iv.mpf([mpf(float(a)), mpf(float(b))]) for a, b in zip(lo, hi)]

def mp_test(lo, hi, mode, order=(3, 1, 2)):
    """Rigorous test of one box. Returns the code of the first test that certifies it, or 0."""
    B = MPBackend
    g, tau, eta, u, z = mp_box(lo, hi)
    rho, dl, s = params(B, g, tau, eta, u, z, mode)
    F = None
    for c in order:
        if c == 3:
            if g.a >= 0.5 and Lam(B, g, tau, eta, rho, dl, s).a > 0: return 3
        elif c == 1:
            F, _ = FG(B, g, tau, eta, rho, dl, s, need_G=False)
            if F.b <= 0: return 1
        elif c == 2:
            _, G = FG(B, g, tau, eta, rho, dl, s)
            if G.a > 0: return 2
    return 0

MP_EXTRA_DEPTH = 6

def split(lo, hi, scale):
    w = (hi - lo)/scale
    k = np.argmax(w, axis=1)
    mid = 0.5*(lo[np.arange(len(lo)), k] + hi[np.arange(len(lo)), k])
    lo1, hi1, lo2, hi2 = lo.copy(), hi.copy(), lo.copy(), hi.copy()
    hi1[np.arange(len(lo)), k] = mid; lo2[np.arange(len(lo)), k] = mid
    return np.concatenate([lo1, lo2]), np.concatenate([hi1, hi2])

def mp_certify_leaf(args):
    lo, hi, code, mode, scale = args
    order = (code,) + tuple(c for c in (3, 1, 2) if c != code)
    stack = [(np.array(lo), np.array(hi), 0)]
    out_cert, out_fail, nev = [], [], 0
    while stack:
        l, h, d = stack.pop()
        nev += 1
        try:
            c = mp_test(l, h, mode, order)
        except (ValueError, ZeroDivisionError):
            c = 0
        if c:
            out_cert.append((l, h, c)); continue
        if d >= MP_EXTRA_DEPTH:
            out_fail.append((l, h)); continue
        L, H = split(l[None], h[None], scale)
        stack += [(L[0], H[0], d + 1), (L[1], H[1], d + 1)]
    return out_cert, out_fail, nev

def bnb(lo0, hi0, mode, scale, maxdepth, maxleaves, log):
    lo = np.array([lo0], float); hi = np.array([hi0], float)
    leaves_lo, leaves_hi, leaves_code = [], [], []
    unc_lo, unc_hi = [], []
    nev = 0
    for depth in range(maxdepth + 1):
        if len(lo) == 0: break
        with np.errstate(all='ignore'):
            code, mg = float_eval(lo, hi, mode)
        nev += len(lo)
        ok = code > 0
        leaves_lo.append(lo[ok]); leaves_hi.append(hi[ok]); leaves_code.append(code[ok])
        lo, hi = lo[~ok], hi[~ok]
        log(f"  depth {depth:3d}: evaluated {len(ok):9d}, certified {ok.sum():9d}, open {len(lo):9d}")
        if depth == maxdepth or sum(len(x) for x in leaves_lo) + 2*len(lo) > maxleaves:
            break
        lo, hi = split(lo, hi, scale)
    unc_lo, unc_hi = lo, hi
    return (np.concatenate(leaves_lo), np.concatenate(leaves_hi), np.concatenate(leaves_code), unc_lo, unc_hi, nev)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name'); ap.add_argument('box', nargs=10, type=float); ap.add_argument('mode', choices=['log', 'lin'])
    ap.add_argument('--maxdepth', type=int, default=60); ap.add_argument('--maxleaves', type=int, default=4000000)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--mpsample', type=int, default=2000, help='leaves re-checked with mpmath.iv (0 = none)')
    ap.add_argument('--mpall', action='store_true', help='re-check every leaf with mpmath.iv (slow)')
    a = ap.parse_args()
    lo0 = np.array(a.box[0::2]); hi0 = np.array(a.box[1::2])
    # scaled widths: the B&B bisects the coordinate with the largest width/scale
    scale = np.array([0.05, 0.05, 0.05, 1.0, 1.0 if a.mode == 'log' else 1e-3])
    outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runs'); os.makedirs(outdir, exist_ok=True)
    logf = open(os.path.join(outdir, a.name + '.log'), 'w')
    def log(m):
        print(m, flush=True); logf.write(m + '\n'); logf.flush()
    log(f"run {a.name}: box lo={lo0.tolist()} hi={hi0.tolist()} mode={a.mode} scale={scale.tolist()} maxdepth={a.maxdepth}")
    t0 = time.time()
    L, H, C, UL, UH, nev = bnb(lo0, hi0, a.mode, scale, a.maxdepth, a.maxleaves, log)
    t1 = time.time()
    vol = lambda l, h: float(np.prod((h - l)/(hi0 - lo0), axis=1).sum()) if len(l) else 0.0
    log(f"STAGE 1 (rigorous float64 intervals): {nev} box evaluations, {len(L)} certified leaves "
        f"(F<=0: {(C==1).sum()}, G>=0: {(C==2).sum()}, Lambda>0: {(C==3).sum()}), "
        f"{len(UL)} UNCERTIFIED boxes, uncertified volume fraction {vol(UL, UH):.3e}, {t1-t0:.1f}s")
    if len(UL):
        dl = (10**UL[:, 4], 10**UH[:, 4]) if a.mode == 'log' else (UL[:, 4], UH[:, 4])
        log("   hull of uncertified: " + "  ".join(f"{n}[{UL[:,j].min():.5g},{UH[:,j].max():.5g}]" for j, n in enumerate(NAMES))
            + f"   (delta in [{dl[0].min():.4g},{dl[1].max():.4g}])")
        # where in delta the uncertified volume sits
        w = np.prod((UH - UL)/(hi0 - lo0), axis=1)
        edges = np.linspace(lo0[4], hi0[4], 13)
        hist = [w[(UL[:, 4] >= edges[k]) & (UL[:, 4] < edges[k+1])].sum() for k in range(12)]
        log("   uncertified volume by z-bin: " + ", ".join(f"[{edges[k]:.3g},{edges[k+1]:.3g}): {hist[k]:.2e}" for k in range(12) if hist[k] > 0))
    if os.environ.get('CAP_NOSAVE'):     # disk guard (30 Nov): save no boxes; the log has the verdict
        pass                              # nothing saved: the open boxes alone reached 400 MB per cell
    else:
        np.savez(os.path.join(outdir, a.name + '_stage1.npz'), L=L, H=H, C=C, UL=UL, UH=UH, lo0=lo0, hi0=hi0)
    # stage 2: independent re-check with mpmath.iv
    n2 = len(L) if a.mpall else min(a.mpsample, len(L))
    if n2 == 0:
        log(f"total time {time.time()-t0:.1f}s"); return
    idx = np.arange(len(L)) if a.mpall else np.random.default_rng(0).choice(len(L), n2, replace=False)
    from multiprocessing import Pool
    jobs = [(L[i], H[i], int(C[i]), a.mode, scale) for i in idx]
    ncert, nfail, nev2, same = 0, 0, 0, 0
    with Pool(a.workers) as pool:
        for k, (c, f, n) in enumerate(pool.imap(mp_certify_leaf, jobs, chunksize=16)):
            ncert += len(c); nfail += len(f); nev2 += n
            same += (len(f) == 0 and len(c) == 1 and c[0][2] == jobs[k][2])
    t2 = time.time()
    log(f"STAGE 2 (mpmath.iv prec {iv.prec}, independent re-check of {n2} {'(all)' if a.mpall else 'random'} leaves): "
        f"{same} certified by mpmath with the same test and no further split, "
        f"{n2 - same - nfail} needed another test or a split, {nfail} sub-boxes NOT certified by mpmath; "
        f"{nev2} evaluations, {t2-t1:.1f}s with {a.workers} workers")
    log(f"total time {t2-t0:.1f}s")

if __name__ == '__main__':
    main()
