"""SHARPER-MARGIN verifier: 0 <= gamma <= G1 = 0.47 (T1, T2: gamma <= 1/2), omega = rho/eta^2 >= OM0, EVERY rho (both sides of tau eta^2).
Units: l = sqrt(rho), eta = e l, 1 - s = l z, 1 - x = l al, 1 - y = l be, r = p/l = z/s with p = (1-s)/s; k = 1 - gamma, P = 1 - 2 gamma.
f(p) = R_tau rho^gamma = l^(1-2k) phi(r); a saddle has f' >= 0.  w = 1 + l r, a = 1 + 2 e r + r^2, b = 1 + r^2, q = 1 + e r + r^2,
  psi(r) = q^(1+k) phi'(r) = -{ tau [(q/a)^(1+k) na - (q/b)^(1+k) nb] + (1-2 tau) nq },
  na = 2 k (e^2-1) w + P (1-e l) a,  nb = 2 k w - P b,  nq = k (r+e-l)(e+2r) - q.
  T1  NS: om <= OM0, eta >= ET0, om s^2 + u^2 >= 1/16           (gamma, tau, eta, om, s)      [N1 of verify_lo and a hand bound for u >= 7 do the rest]
  T2  NS: om <= OM0, eta <= ET0, u <= 7, om s^2 + u^2 >= 1/16   (gamma, tau, eta, om, u)
  SR  NS (psi < 0): r >= R1                                      (gamma, tau, e, l, v), v = 1/r
  SZ  NS: z >= ZM                                                (gamma, tau, e, d, v), v = 1/z, l = d v
  UQ  uniqueness: at every r in [0, R1], psi >= 0 or psi' != 0 or psi'' < 0   (gamma, tau, e, l, r).  So psi has no negative interior minimum.
The cross (low <= s <= high) is covered by charts in which no point is invalid (except in Q):
  P1, P2   l <= 1/U, 1 - low <= U l: one of al, be is z + (U-z) p, the other z c          (gamma, tau, e, l, z, p, c)
  Q1, Q2   l <= 1/U, 1 - low >= U l: low = 1 - a, l = r a, r <= 1/U; high = 1 - l z c     (gamma, tau, e, a, r, z, c)
  L1, L2   l >= 1/U, e <= 1:  low = s w, high = s + (1-s) c                               (gamma, tau, e, l, s, w, c)
  H1, H2   e >= 1 (om <= 1), eta >= 1/U (contains l >= 1/U):  same, in eta units          (gamma, tau, eta, om, s, w, c)
In P1, Q1, L1, H1 the low coordinate is x; in P2, Q2, L2, H2 it is y.
P, L, H use general units (R, E, lam): rho = lam^2 R, eta = lam E, i.e. (1, e, l) or (om, 1, eta), u = (1-s)/lam.  Exactly,
  G = P [tau ((1-eta) A^-k + B^-k) + (1-2 tau) Q^-k] + k s J,  J = 2 tau [(E^2-R) A^(-1-k) - R B^(-1-k)] + (1-2 tau) Q^(-1-k) [V^2 - R - c2 Q],
and P >= 0, so J > 0 is also an NS test (T1, T2 use it too).  P, L, H keep the C term gamma lam f s^(1-2 gamma) (x y)^(-k) (f = lam^(2k-1) F_R).  In P it is bounded with
(x y)^(-k) and with low <= s; in L, H it equals gamma lam f s^-gamma (w high)^-k.  Q drops it, and uses X/(S gamma) >= H^gamma T1/a^2 + gamma H^(-k) T2, also >= k^(-k) T2^gamma (T1/a^2)^k (AM-GM,
if T1, T2 > 0), also = H^(-k) (r T1 + gamma T2) for any sign of T1, H = a l.
Codes: 5 empty (e l > 1, l > 1, l z > 1, or outside the region), 1 F <= 0 (P, L, H only), 2 NS (in UQ: psi >= 0), 4 X, 3 psi' != 0 or psi'' < 0 (UQ),
  6 k (rho - tau eta^2) + gamma (1 + rho - eta) > M with rho >= tau eta^2 (Lemma lem:coopmargin(a)).
Run: python -I verify_sh.py CASE NAME OUTDIR [--g LO HI] [--t LO HI] [--maxboxes N] [--save]"""
import sys, os, time, argparse
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'cap'))
import verify_p1 as V1, verify_p2 as V2
from verify_p1 import FI, FloatBackend as B
_oldlog = B.log
def _log(x):
    r = _oldlog(x); nan = np.isnan(x.lo) | np.isnan(x.hi) | np.isnan(r.lo) | np.isnan(r.hi)
    return FI(np.where(nan, -np.inf, r.lo), np.where(nan, np.inf, r.hi))
B.log = staticmethod(_log)
dn, up = V1._dn, V1._up
P = lambda v: FI(v, v)
pos = lambda x: FI(np.maximum(x.lo, 0.0), np.maximum(x.hi, 0.0))
clip = lambda x, a, b: FI(np.clip(x.lo, a, b), np.clip(x.hi, a, b))
def meet(a, b): return FI(np.maximum(a.lo, b.lo), np.minimum(a.hi, b.hi))
def sq(x):
    m = np.maximum(np.abs(x.lo), np.abs(x.hi)); n = np.where((x.lo <= 0) & (x.hi >= 0), 0.0, np.minimum(np.abs(x.lo), np.abs(x.hi)))
    return FI(np.maximum(dn(n*n), 0.0), up(m*m))
def pw(Y, e): return B.exp(e*B.log(Y))                       # Y^e
nnl = lambda a: np.where(np.isnan(a), -np.inf, a)
def mix(tau, la, lb):
    """Lower bound of tau*a + (1-2tau)*b given a >= la, b >= lb (numbers): affine in tau, so check both ends."""
    out = np.full_like(la, np.inf)
    with np.errstate(all='ignore'):
        for t in (tau.lo, tau.hi):
            T = P(t); th = pos(1 - 2*T); z = np.zeros_like(t)
            p1 = np.where(T.lo == 0, z, (T*P(la)).lo); p2 = np.where(th.hi == 0, z, (th*P(lb)).lo)
            out = np.minimum(out, nnl(dn(p1 + p2)))
    return out



OM0, ET0, G1, EM, U_, ZM, R1, M = 0.1, 0.08, 0.47, 3.163, 5.0, 4.7, 24.0, 0.23
assert EM*EM > 10.001 and ZM < U_
def ROOT_():
    g = (0, G1); t = (0, .5); e = (0, EM); l = (0, 1)
    R = {'T1': [(0, .5), t, (ET0, 1), (0, OM0), (0, 1)], 'T2': [(0, .5), t, (0, ET0), (0, OM0), (0, 7)],
         'SR': [g, t, e, l, (0, up(1/R1))], 'SZ': [g, t, e, (0, 1), (0, up(1/ZM))], 'UQ': [g, t, e, l, (0, R1)]}
    u5 = up(1/U_); d5 = dn(1/U_)
    for c in ('P1', 'P2'): R[c] = [g, t, e, (0, u5), (0, ZM), (0, 1), (0, 1)]
    for c in ('L1', 'L2'): R[c] = [g, t, (0, 1), (d5, 1), (0, 1), (0, 1), (0, 1)]
    for c in ('H1', 'H2'): R[c] = [g, t, (d5, 1), (OM0, 1), (0, 1), (0, 1), (0, 1)]
    for c in ('Q1', 'Q2'): R[c] = [g, t, e, (0, 1), (0, up(1/U_)), (0, ZM), (0, 1)]
    return {c: [tuple(float(x) for x in q) for q in v] for c, v in R.items()}
ROOT = ROOT_()
def dec(Z, a, b, g):                                         # a, b >= 0 numbers: a Z^(-1-k) + b Z^(-k) decreases in Z
    L = B.log(P(np.maximum(Z.hi, 1e-290)))
    return nnl((P(np.maximum(a, 0.0))*B.exp((g - 2)*L) + P(np.maximum(b, 0.0))*B.exp((g - 1)*L)).lo)
def one(Z, a, p):                                            # lower bound of a Z^p, p < 0, a number: at sup Z if a >= 0, at inf Z if a < 0
    h = B.exp(p*B.log(P(np.maximum(Z.hi, 1e-290)))); l = B.exp(p*B.log(P(np.maximum(Z.lo, 1e-290))))
    return np.where(a == 0, 0.0, np.where(a > 0, nnl((P(np.maximum(a, 0.0))*h).lo), np.where(Z.lo > 1e-290, nnl((P(np.minimum(a, 0.0))*l).lo), -np.inf)))
def pr(x, y):                                                # x*y when x >= 0: the lower bound is >= 0 if inf x, inf y >= 0 (outward rounding alone gives -5e-324 at 0)
    z = x*y; return FI(np.where((x.lo >= 0) & (y.lo >= 0), np.maximum(z.lo, 0.0), z.lo), z.hi)
def two(Z, a, b, g):                                         # lower bound of a Z^(-1-k) + b Z^(-k): if inf a, inf b >= 0 it decreases in Z (Z may touch 0)
    return np.where((a.lo >= 0) & (b.lo >= 0), dec(Z, a.lo, b.lo, g), V2.f_lower(Z, a, b, g).lo)
def Gab(g, e2m1, p1, s, A, Bq, Q, V2m1, gkV, sc):
    k = 1 - g; P_ = 1 - 2*g; ks = 2*(k*s)*sc; Ap, Bp, Qp = pw(A, -k), pw(Bq, -k), pw(Q, -k)
    return (Ap*((ks*e2m1)/A + P_*p1) - Bp*(ks/Bq - P_)).lo, (Qp*((k*s*V2m1)/Q - gkV)).lo, (Ap, Bp, Qp)
# second-order jets in r: triples (value, d/dr, d^2/dr^2) of intervals
def jm(u, v): return (u[0]*v[0], u[0]*v[1] + u[1]*v[0], u[0]*v[2] + 2*(u[1]*v[1]) + u[2]*v[0])
def ja(u, v): return tuple(x + y for x, y in zip(u, v))
def js(c, u): return tuple(c*x for x in u)
def jratio(Nn, Dd, p):                                       # (N/D)^p for quadratics N, D > 0
    R0 = Nn[0]/Dd[0]; L1 = Nn[1]/Nn[0] - Dd[1]/Dd[0]; L2 = Nn[2]/Nn[0] - sq(Nn[1]/Nn[0]) - (Dd[2]/Dd[0] - sq(Dd[1]/Dd[0]))
    y = pw(R0, p); pl = p*L1; return (y, y*pl, y*(sq(pl) + p*L2))
def cross(case, V, code, X, margin):
    g, tau = V[:2]; k = 1 - g; P_ = 1 - 2*g
    if case[0] == 'H': lam, R = V[2:4]; E = P(np.ones_like(lam.lo)); eta = lam
    else: E, lam = V[2:4]; R = P(np.ones_like(lam.lo)); eta = clip(E*lam, 0.0, 1.0)      # eta <= 1 at every point of P and L
    if case[0] == 'P': u = V[4]; s = B.one_minus(lam*u)
    else: s = V[4]; d = B.one_minus(s); u = d/lam; u = FI(np.maximum(u.lo, 0.0), u.hi)
    rho = sq(lam)*R; om1 = B.one_minus(eta); E2 = sq(E); lR = lam*R; s2 = sq(s); u2 = sq(u); Esu = E*(s*u)
    Bq = R*s2 + u2; Q = Bq + Esu; A = Q + Esu; W = u + (E - lR)*s; Ma = s*(E - lR) + om1*u; m3 = u - lR*s
    Ap, Bp, Qp = pw(A, -k), pw(Bq, -k), pw(Q, -k); c1, c2, c3 = rho + (1 - 2*eta), rho + om1, 1 + rho
    D = E2 - R; ks = k*s; aA, aB, aQ = Ap/A, Bp/Bq, Qp/Q; N = sq(W) - R - c2*Q
    Ja = (2*(aA*D - aB*R)).lo; Jb = (aQ*N).lo; J = nnl(mix(tau, nnl(Ja), nnl(Jb)))
    Pp = pos(P_); ga = (Pp*(Ap*om1 + Bp) + 2*ks*(aA*D - aB*R)).lo; gb = (Pp*Qp + ks*(aQ*N)).lo
    ga2 = (Ap*((2*ks*D)/A + P_*om1) - Bp*((2*ks*R)/Bq - P_)).lo; gb2 = (Qp*((ks*(sq(W) - R))/Q - (g - k*(lam*W)))).lo
    G = np.maximum(nnl(mix(tau, nnl(ga), nnl(gb))), nnl(mix(tau, nnl(ga2), nnl(gb2)))); G = np.maximum(G, np.where(J > 0, J, -np.inf))
    if case[0] == 'P':
        al = clip(u + pos(U_ - u)*V[5], 0.0, U_); be = u*V[6]; xl, xo = B.one_minus(lam*al), B.one_minus(lam*be)
    else:
        w = V[5]; xl = clip(s*w, 0.0, 1.0); al = clip(d + s*B.one_minus(w), 0.0, 1.0)/lam; bh = clip(d*B.one_minus(V[6]), 0.0, 1.0); be = bh/lam; xo = B.one_minus(bh)
    if case[1] == '2': al, be = be, al; x, y = xo, xl
    else: x, y = xl, xo
    ab = al*be; xy = x*y; q3 = R*xy + ab; q2 = q3 + E*(al*y); q1 = meet(q2 + E*(x*be), R*xy + E*(al + be) + ab*(1 - 2*eta)); q1 = FI(np.maximum(q1.lo, 0.0), q1.hi)
    kR = np.maximum((k*R).lo, 0.0)
    Y = mix(tau, nnl(dn(two(q1, pr(k, R - E2), pr(g, c1), g) + dec(q3, kR, (g*c3).lo, g))), dec(q2, kR, (g*c2).lo, g))
    fa, fb = Ma*Ap + m3*Bp, W*Qp; Flo = mix(tau, nnl(fa.lo), nnl(fb.lo)); Fhi = -mix(tau, nnl((-fa).lo), nnl((-fb).lo))
    cl_ = lambda t: P(np.clip(t, 1e-290, 1.0))
    if case[0] == 'P':
        c_a = np.maximum(dn(np.maximum(pw(cl_(s.lo), Pp).lo, 0.0)*np.maximum(B.exp(-(k*B.log(cl_(xy.hi)))).lo, 0.0)), 0.0)        # s^P (xy)^-k
        c_b = np.maximum(B.exp(-(g*B.log(cl_(s.hi))) - k*B.log(cl_(xo.hi))).lo, 0.0); cf = np.fmax(nnl(c_a), nnl(c_b))           # low <= s
    else: cf = np.maximum(B.exp(-(g*B.log(cl_(s.hi))) - k*B.log(cl_(up(V[5].hi*xo.hi)))).lo, 0.0)                                   # s^-g (w high)^-k
    ct = dn(dn(np.maximum(dn(g.lo*lam.lo), 0.0)*np.maximum(nnl(Flo), 0.0))*cf); ct = np.where(np.isfinite(ct), np.maximum(ct, 0.0), 0.0)
    Lh = P(np.clip(lam.hi, 1e-290, 1.0)); mt = up(margin*np.minimum(B.exp(2*(P(dn(1 - g.hi))*B.log(Lh))).hi, 1.0))
    X = nnl(dn(nnl(dn(nnl(Y) + ct)) - mt))
    te = tau*E2; hand = ((R - te).lo >= 0) & ((k*(sq(lam)*(R - te)) + g*c2).lo > margin)
    code[Fhi <= 0] = 1; code[hand] = 6; code[X > 0] = 4; code[G > 0] = 2
    return code, nnl(G), X
def evaluate(case, lo, hi, margin=M):
    V = [FI(lo[:, i], hi[:, i]) for i in range(lo.shape[1])]; n = len(lo); code = np.zeros(n, int); X = np.full(n, -np.inf); zz = np.zeros(n)
    with np.errstate(all='ignore'):
        g, tau = V[:2]; k = 1 - g; P_ = 1 - 2*g
        if case in ('T1', 'T2'):
            eta, om = V[2:4]
            if case == 'T2': u = V[4]; s = B.one_minus(eta*u)
            else: s = V[4]; u = B.one_minus(s)/eta
            b = om*sq(s) + sq(u); W = s*B.one_minus(eta*om) + u; k2s = 2*(k*s)
            A = b + 2*(s*u); Q = b + s*u; Ap, Bp, Qp = pw(A, -k), pw(b, -k), pw(Q, -k)
            ga = (Ap*((k2s*B.one_minus(om))/A + P_*B.one_minus(eta)) - Bp*((k2s*om)/b - P_)).lo
            gb = (Qp*((k*s*(sq(W) - om))/Q - (g - k*(eta*W)))).lo
            G = mix(tau, nnl(ga), nnl(gb)); c2 = eta*eta*om + B.one_minus(eta)
            Ja = (2*((Ap*B.one_minus(om))/A - (Bp*om)/b)).lo; Jb = ((Qp*(sq(W) - om - c2*Q))/Q).lo; J = mix(tau, nnl(Ja), nnl(Jb))
            G = np.maximum(nnl(G), nnl(J)); code[G > 0] = 2; code[b.hi < 0.0625] = 5; return code, nnl(G), X
        e = V[2]; e2 = sq(e)
        if case == 'SR':                                     # -r^(2k) phi'
            l, v = V[3:5]; el = e*l; wv = v*(v + l); a = sq(v) + 2*(e*v) + 1; b = sq(v) + 1; q = sq(v) + e*v + 1
            ga = (pw(a, -k)*((2*k*(e2 - 1)*wv)/a + P_*B.one_minus(el)) - pw(b, -k)*((2*k*wv)/b - P_)).lo
            gb = (pw(q, -k)*((k*(1 + (e - l)*v)*(e*v + 2))/q - 1)).lo
            G = mix(tau, nnl(ga), nnl(gb)); code[G > 0] = 2; code[el.lo > 1] = 5; return code, nnl(G), X
        if case == 'SZ':
            d, v = V[3:5]; l = d*v; s = B.one_minus(d); sv = s*v; v2 = sq(v); Bq = sq(sv) + 1; Q = Bq + e*sv; A = Q + e*sv; W = 1 + (e - l)*sv
            ga, gb, _ = Gab(g, e2 - 1, B.one_minus(e*l), s, A, Bq, Q, sq(W) - v2, g - k*(d*W), v2)
            G = mix(tau, nnl(ga), nnl(gb)); code[G > 0] = 2; code[((e*l).lo > 1) | (l.lo > 1)] = 5; return code, nnl(G), X
        if case == 'UQ':
            l, r = V[3:5]; el = e*l; o1 = P(zz + 1); o0 = P(zz); o2 = P(zz + 2); r2 = sq(r); er = e*r
            b = (r2 + 1, 2*r, o2); q = (r2 + er + 1, 2*r + e, o2); a = (r2 + 2*er + 1, 2*(r + e), o2); w = (1 + l*r, l, o0)
            na = ja(js(2*k*(e2 - 1), w), js(P_*B.one_minus(el), a)); nb = ja(js(2*k, w), js(-P_, b))
            V1 = r + e - l; qp = e + 2*r
            nq = (k*(V1*qp) - q[0], k*(qp + 2*V1) - q[1], 4*k - o2)
            Ta = jm(jratio(q, a, 1 + k), na); Tb = jm(jratio(q, b, 1 + k), nb)
            J = [Ta[i] - Tb[i] for i in range(3)]            # psi = -(tau J + (1-2 tau) nq)
            lo_ = [mix(tau, nnl((-J[i]).lo), nnl((-nq[i]).lo)) for i in range(3)]; up_ = [-mix(tau, nnl(J[i].lo), nnl(nq[i].lo)) for i in range(3)]
            bst = np.maximum(np.maximum(nnl(lo_[1]), nnl(-up_[1])), nnl(-up_[2]))
            code[bst > 0] = 3; code[lo_[0] >= 0] = 2; code[el.lo > 1] = 5
            return code, nnl(np.maximum(bst, nnl(lo_[0]))), nnl(-up_[2])
        if case[0] in 'PLH': return cross(case, V, code, X, margin)
        a, r, z, c = V[3:7]; l = a*r
        dl = l*z; s = B.one_minus(dl); dl = clip(dl, 0.0, 1.0); rho = sq(l); el = e*l; om1 = B.one_minus(el); te = tau*e2
        empty = (el.lo > 1) | (l.lo > 1) | ((l*z).lo > 1)
        Bq = sq(s) + sq(z); esz = e*(s*z); Q = Bq + esz; A = Q + esz; W = z + (e - l)*s
        ga, gb, (Ap, Bp, Qp) = Gab(g, e2 - 1, om1, s, A, Bq, Q, sq(W) - 1, g - k*(l*W), P(zz + 1))
        G = mix(tau, nnl(ga), nnl(gb))
        c1, c2, c3 = rho + (1 - 2*el), rho + om1, 1 + rho; e1 = 1 - e2
        ga1 = k*(rho*(1 - te)) + g*c2; hand = (te.hi <= 1) & (ga1.lo > margin)
        if case[0] == 'Q':
            xl = B.one_minus(a); dc = z*c; o = B.one_minus(l*dc); q3 = r*(xl*o) + dc; big = e*o; small = e*(r*(dc*xl))
            q2 = q3 + (big if case == 'Q1' else small); q1 = q2 + (small if case == 'Q1' else big); q1 = FI(np.maximum(q1.lo, 0.0), q1.hi)
            T1 = nnl(mix(tau, nnl(dn(one(q1, (k*e1).lo, g - 2) + dec(q3, k.lo, zz, g))), dec(q2, k.lo, zz, g)))
            T2 = nnl(mix(tau, nnl(dn(one(q1, c1.lo, g - 1) + dec(q3, zz, c3.lo, g))), dec(q2, zz, np.maximum(c2.lo, 0.0), g)))
            ok = (T1 > 0) & (T2 > 0); t1 = P(np.where(ok, np.minimum(T1, 1e300), 1.0)); t2 = P(np.where(ok, np.minimum(T2, 1e300), 1.0)); ah = P(np.maximum(a.hi, 1e-290))
            am = np.where(ok, B.exp(g*B.log(t2) + k*(B.log(t1) - 2*B.log(ah)) - k*B.log(k)).lo, -np.inf)
            Hh = P(np.clip(up(a.hi*l.hi), 1e-290, 1.0)); Hl = P(np.clip(dn(a.lo*l.lo), 1e-290, 1.0)); a2 = up(a.hi*a.hi)
            Lg = np.maximum(np.where(dn(a.lo*l.lo) > 1e-290, B.exp(P(g.hi)*B.log(Hl)).lo, 0.0), 0.0); Hk = np.maximum(B.exp(-(k*B.log(Hh))).lo, 0.0)
            direct = np.where((T1 >= 0) & (T2 >= 0), dn(dn(dn(Lg*T1)/a2) + dn(dn(g.lo*Hk)*T2)), -np.inf)
            # third bound, for any sign of T1: H^gamma/a^2 = r H^(-k), so X/(S gamma) >= H^(-k) (r T1 + gamma T2)
            Yc = nnl(mix(tau, nnl(dn(two(q1, pr(r, pr(k, e1)), pr(g, c1), g) + dec(q3, np.maximum((r*k).lo, 0.0), (g*c3).lo, g))), dec(q2, np.maximum((r*k).lo, 0.0), (g*c2).lo, g)))
            comb = np.where(Yc > 0, dn(np.maximum(Yc, 0.0)*Hk), Yc)        # H^(-k) >= Hk >= 0; if Yc <= 0 this is only a search hint and never certifies
            X = nnl(dn(np.fmax(np.fmax(nnl(am), nnl(direct)), nnl(comb)) - margin))
        code[hand] = 6; code[X > 0] = 4; code[G > 0] = 2; code[empty] = 5
    return code, nnl(G), X

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('case', choices=sorted(ROOT)); ap.add_argument('name'); ap.add_argument('outdir')
    ap.add_argument('--maxboxes', type=int, default=20000000); ap.add_argument('--margin', type=float, default=0.23); ap.add_argument('--batch', type=int, default=20000)
    ap.add_argument('--g', type=float, nargs=2); ap.add_argument('--t', type=float, nargs=2); ap.add_argument('--save', action='store_true')
    a = ap.parse_args(); R = [list(q) for q in ROOT[a.case]]
    if a.t: assert 0 <= a.t[0] < a.t[1] <= .5; R[1] = a.t
    if a.g: assert R[0][0] <= a.g[0] < a.g[1] <= R[0][1]; R[0] = a.g
    lo0 = np.array([float(q[0]) for q in R]); hi0 = np.array([float(q[1]) for q in R]); D = len(lo0)
    os.makedirs(a.outdir, exist_ok=True); lf = open(os.path.join(a.outdir, a.name + '.log'), 'w')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    log(f"SH run {a.name}: case {a.case} box lo={lo0.tolist()} hi={hi0.tolist()} maxboxes={a.maxboxes} margin={a.margin}")
    T = time.time(); st = [(lo0[None], hi0[None], np.zeros(1, int))]; nev = 0; nc = np.zeros(7, int); dm = 0; OL, OH, LV = [], [], []
    fix = lambda z: np.nan_to_num(z, nan=-1e300, neginf=-1e300, posinf=1e300)
    while st:
        lo, hi, dep = st.pop()
        if nev + (2*D + 1)*len(lo) > a.maxboxes:
            for l, h, _ in st + [(lo, hi, dep)]: OL.append(l); OH.append(h)
            break
        code, ns, X = evaluate(a.case, lo, hi, a.margin); nev += len(lo); dm = max(dm, int(dep.max())); nc += np.bincount(code, minlength=7); ok = code > 0
        if a.save: LV.append((lo[ok], hi[ok], code[ok].astype(np.int8)))
        lo, hi, dep, ns, X = lo[~ok], hi[~ok], dep[~ok], fix(ns[~ok]), fix(X[~ok])
        sk = dep >= 150
        if sk.any(): OL.append(lo[sk]); OH.append(hi[sk]); lo, hi, dep, ns, X = lo[~sk], hi[~sk], dep[~sk], ns[~sk], X[~sk]
        if not len(lo): continue
        wd = (hi - lo)/(hi0 - lo0); r = np.arange(len(lo)); k = np.argmax(wd, 1); gn = np.empty((len(lo), D)); gx = gn.copy()
        for j in range(D):
            l2, h2 = lo.copy(), hi.copy(); m = 0.5*(lo[:, j] + hi[:, j]); l2[:, j] = m; h2[:, j] = m
            _, q1, q2 = evaluate(a.case, l2, h2, a.margin); gn[:, j], gx[:, j] = fix(q1), fix(q2)
        nev += D*len(lo); useX = (dep % 2 == 1) & ((a.case[0] in 'PQLH') | (a.case == 'UQ'))
        for sel, gg, bs in ((~useX, gn, ns), (useX, gx, X)):
            b = np.argmax(gg, 1); use = sel & (gg[r, b] > bs + 1e-9) & (wd[r, b] > 1e-4*wd.max(1)); k = np.where(use, b, k)
        mid = 0.5*(lo[r, k] + hi[r, k]); h1, l2 = hi.copy(), lo.copy(); h1[r, k] = mid; l2[r, k] = mid
        NL, NH, ND = np.concatenate([lo, l2]), np.concatenate([h1, hi]), np.concatenate([dep + 1]*2)
        for i in range(0, len(NL), a.batch): st.append((NL[i:i+a.batch], NH[i:i+a.batch], ND[i:i+a.batch]))
    OL = np.concatenate(OL) if OL else np.empty((0, D)); OH = np.concatenate(OH) if OH else np.empty((0, D))
    log(f"  {nev} evaluations, depth {dm}, certified: empty {nc[5]}, F<=0 {nc[1]}, NS {nc[2]}, UQ {nc[3]}, X>margin {nc[4]}, hand {nc[6]}; OPEN {len(OL)} boxes, "
        f"volume fraction {float(np.prod((OH-OL)/(hi0-lo0),1).sum()):.3e}, {time.time()-T:.1f}s")
    if len(OL): log("     hull of open: " + "  ".join(f"[{OL[:,j].min():.4g},{OH[:,j].max():.4g}]" for j in range(D)))
    log(f"SH VERDICT {'CERTIFIED' if len(OL) == 0 else 'NOT CERTIFIED'}: open boxes {len(OL)}")
    if a.save and len(OL) == 0:
        np.savez_compressed(os.path.join(a.outdir, a.name + '_leaves.npz'), lo=np.concatenate([q[0] for q in LV]), hi=np.concatenate([q[1] for q in LV]), code=np.concatenate([q[2] for q in LV]))
if __name__ == '__main__': main()
