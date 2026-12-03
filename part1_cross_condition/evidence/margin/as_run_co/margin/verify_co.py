"""MARGIN verifier for rho >= tau eta^2 and gamma in [0, 3/32]: X/(S gamma) > 1/32 on K_x when s is a saddle and C > 0.
Only rho - tau eta^2 <= 0.0345 is needed: kappa (rho - tau eta^2) >= 1/32 already gives the margin (Lemma lem:coop, Q1 <= 1), and (1/32)/(29/32) = 1/29 < 0.0345.
Units: l = sqrt(rho), eta = e l, 1 - s = l z, 1 - x = l al, 1 - y = l be, k = 1 - gamma, P = 1 - 2 gamma.  G_R = l^(-2k) G (formulas_co.py):
  G_a = A^(-1-k) [2 k s (e^2-1) + P (1-e l) A] - B^(-1-k) [2 k s - P B],  G_b = Q^(-1-k) [k s (V^2-1) - (gamma - k l V) Q].   NS: G > 0.
om = 1/e^2 <= OM0 is done in eta units (T1, T2, and N1, N5 of verify_lo, which do not use om < tau).  The rest has e <= EM, EM^2 > 1/OM0.
  T1  NS: om <= OM0, eta >= ET0, om s^2 + u^2 >= 1/16                      (gamma, tau, eta, om, s)
  T2  NS: om <= OM0, eta <= ET0, u <= 7, om s^2 + u^2 >= 1/16              (gamma, tau, eta, om, u)
  S1  NS: D <= z <= 2                                                      (gamma, tau, e, l, z)
  S2  NS: z >= 2, with v = 1/z, l = d v (z^(2k) G)                          (gamma, tau, e, d, v)
Then z <= D, so the saddles are in (s_low, 1) with s_low = 1 - D l:
  R        NS or X/(S gamma) > M at al = z + (D-z) p, be = z + (D-z) q        (gamma, tau, e, l, z, p, q)   (the square)
  P1, P2   NS or ...: one of al, be is z + (U-z) p, the other z c            (gamma, tau, e, l, z, p, c)   (the cross, 1 - low <= U l)
  Q1, Q2   NS or ...: low coordinate 1 - a, l = r a, r <= 1/U; other 1 - l z c   (gamma, tau, e, a, r, z, c)   (the cross, 1 - low >= U l)
In P1, Q1 the low coordinate is x; in P2, Q2 it is y.  The C term (>= 0) is dropped everywhere.  In R and P: X/(S gamma) >= l^(-2k) Y, tested as
Y > M (sup l)^(2 inf k).  In Q, with H = a l <= 1: X/(S gamma) >= H^gamma T1/a^2 + gamma H^(-k) T2, tested directly, or, when T1, T2 > 0, by
min(T1/(2 a^2), gamma 2^(k/gamma) T2)  (H^gamma >= 1/2 or not; gamma 2^(k/gamma) decreases for gamma < ln 2).
Codes: 5 empty (tau e^2 > 1, e l > 1, l^2 (1 - tau e^2) > 0.0345, 1 - l z < 0, or outside the region), 2 NS, 4 X.
Run: python -I verify_co.py CASE NAME OUTDIR [--g LO HI] [--maxboxes N] [--save]"""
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


OM0, ET0, GM, EM, LM, GAP, D_, U_, M = 0.1, 0.08, 0.09375, 3.163, 0.74, 0.0345, 1.3, 4.0, 0.03125
assert EM*EM > 10.001
def Gab(g, e2m1, p1, s, A, Bq, Q, V2m1, gkV, sc):
    """lower bounds of G_a and G_b; sc multiplies the s-terms (1, or v^2 in S2)."""
    k = 1 - g; P_ = 1 - 2*g; ks = 2*(k*s)*sc
    i = lambda Y: pw(Y, -k)
    Ap, Bp, Qp = i(A), i(Bq), i(Q)
    return (Ap*((ks*e2m1)/A + P_*p1) - Bp*(ks/Bq - P_)).lo, (Qp*((k*s*V2m1)/Q - gkV)).lo
def ROOT_():
    g = (0, GM); t = (0, .5); e = (0, EM); l = (0, LM)
    R = {'T1': [g, t, (ET0, 1), (0, OM0), (0, 1)], 'T2': [g, t, (0, ET0), (0, OM0), (0, 7)], 'S1': [g, t, e, l, (D_, 2)], 'S2': [g, t, e, (0, 1), (0, .5)]}
    for c in ('R', 'P1', 'P2'): R[c] = [g, t, e, l, (0, D_), (0, 1), (0, 1)]
    for c in ('Q1', 'Q2'): R[c] = [g, t, e, (0, 1), (0, 1/U_), (0, D_), (0, 1)]
    return R
ROOT = ROOT_()
def weights(tau, e2, case_vals):
    """lower bound of tau f1 + (1-2tau) f2 + tau f3 (f2, f3 lower bounds), f1 >= f1lo"""
    f1, f2, f3 = case_vals; return mix(tau, nnl(dn(f1 + f3)), f2)
def dec(Z, a, b, g):                                         # a, b >= 0 numbers: a Z^(-1-k) + b Z^(-k) decreases in Z
    L = B.log(P(np.maximum(Z.hi, 1e-290)))
    return nnl((P(np.maximum(a, 0.0))*B.exp((g - 2)*L) + P(np.maximum(b, 0.0))*B.exp((g - 1)*L)).lo)
def one(Z, a, p):                                            # lower bound of a Z^p, p < 0, for a number a: at sup Z if a >= 0, at inf Z if a < 0
    h = B.exp(p*B.log(P(np.maximum(Z.hi, 1e-290)))); l = B.exp(p*B.log(P(np.maximum(Z.lo, 1e-290))))
    return np.where(a == 0, 0.0, np.where(a > 0, nnl((P(np.maximum(a, 0.0))*h).lo), np.where(Z.lo > 1e-290, nnl((P(np.minimum(a, 0.0))*l).lo), -np.inf)))
def evaluate(case, lo, hi, margin=M):
    V = [FI(lo[:, i], hi[:, i]) for i in range(lo.shape[1])]; n = len(lo); code = np.zeros(n, int); X = np.full(n, -np.inf); zz = np.zeros(n)
    with np.errstate(all='ignore'):
        g, tau = V[:2]; k = 1 - g
        if case in ('T1', 'T2'):
            eta, om = V[2:4]
            if case == 'T2': u = V[4]; s = B.one_minus(eta*u); dl = clip(eta*u, 0.0, 1.0)
            else: s = V[4]; dl = B.one_minus(s); u = dl/eta
            b = om*sq(s) + sq(u); W = s*B.one_minus(eta*om) + u; k2s = 2*(k*s); P_ = 1 - 2*g
            A = b + 2*(s*u); Q = b + s*u; Ap, Bp, Qp = pw(A, -k), pw(b, -k), pw(Q, -k)
            ga = (Ap*((k2s*B.one_minus(om))/A + P_*B.one_minus(eta)) - Bp*((k2s*om)/b - P_)).lo
            gb = (Qp*((k*s*(sq(W) - om))/Q - (g - k*(eta*W)))).lo
            G = mix(tau, nnl(ga), nnl(gb)); empty = b.hi < 0.0625
            code[G > 0] = 2; code[empty] = 5; return code, nnl(G), X
        e = V[2]; e2 = sq(e); te = tau*e2
        if case == 'S2':
            d, v = V[3:5]; l = d*v; s = B.one_minus(d); sv = s*v; v2 = sq(v); Bq = sq(sv) + 1; Q = Bq + e*sv; A = Q + e*sv; W = 1 + (e - l)*sv
            ga, gb = Gab(g, e2 - 1, B.one_minus(e*l), s, A, Bq, Q, sq(W) - v2, g - k*(d*W), v2)
            G = mix(tau, nnl(ga), nnl(gb))
            empty = (te.lo > 1) | ((e*l).lo > 1) | (l.lo > LM) | ((sq(l)*(1 - te)).lo > GAP)
            code[G > 0] = 2; code[empty] = 5; return code, nnl(G), X
        if case[0] == 'Q': a, r, z, c = V[3:7]; l = a*r
        else: l, z = V[3:5]
        dl = l*z; s = B.one_minus(dl); dl = clip(dl, 0.0, 1.0); rho = sq(l); el = e*l
        empty = (te.lo > 1) | (el.lo > 1) | (l.lo > LM) | ((rho*(1 - te)).lo > GAP) | ((l*z).lo > 1)
        Bq = sq(s) + sq(z); esz = e*(s*z); Q = Bq + esz; A = Q + esz; W = z + (e - l)*s; om1 = B.one_minus(el)
        ga, gb = Gab(g, e2 - 1, om1, s, A, Bq, Q, sq(W) - 1, g - k*(l*W), P(zz + 1))
        G = mix(tau, nnl(ga), nnl(gb))
        if case != 'S1':
            c1, c2, c3 = rho + (1 - 2*el), rho + om1, 1 + rho; e1 = 1 - e2
            if case[0] == 'Q':
                xl = B.one_minus(a); dc = z*c; o = B.one_minus(l*dc); q3 = r*(xl*o) + dc; big = e*o; small = e*(r*(dc*xl))
                q2 = q3 + (big if case == 'Q1' else small); q1 = q2 + (small if case == 'Q1' else big)
                q1 = FI(np.maximum(q1.lo, 0.0), q1.hi)
                T1 = mix(tau, nnl(dn(one(q1, (k*e1).lo, g - 2) + dec(q3, k.lo, zz, g))), dec(q2, k.lo, zz, g))
                T2 = mix(tau, nnl(dn(one(q1, c1.lo, g - 1) + dec(q3, zz, c3.lo, g))), dec(q2, zz, np.maximum(c2.lo, 0.0), g))
                T1, T2 = nnl(T1), nnl(T2); a2 = up(a.hi*a.hi); Hh = P(np.clip(up(a.hi*l.hi), 1e-290, 1.0)); Hl = P(np.clip(dn(a.lo*l.lo), 1e-290, 1.0))
                gh = P(g.hi); two = dn(g.hi*np.where(g.hi > 0, B.exp(P(np.minimum(dn(dn((1 - g.hi)/np.maximum(g.hi, 1e-290))*0.6931471805), 600.0))).lo, 1e200))
                two = np.where(g.hi > 0, two, 1e200)
                br = np.where((T1 > 0) & (T2 > 0), np.minimum(dn(dn(T1*0.5)/a2), dn(two*T2)), -np.inf)
                Lg = np.maximum(np.where(dn(a.lo*l.lo) > 1e-290, B.exp(gh*B.log(Hl)).lo, 0.0), 0.0); Hk = np.maximum(B.exp(-(k*B.log(Hh))).lo, 0.0)
                direct = np.where((T1 >= 0) & (T2 >= 0), dn(dn(dn(Lg*T1)/a2) + dn(dn(g.lo*Hk)*T2)), -np.inf)
                X = nnl(dn(np.fmax(nnl(br), nnl(direct)) - margin))
            else:
                p, q = V[5:7]
                if case == 'R':
                    Dz = pos(D_ - z); al = clip(z + Dz*p, 0.0, D_); be = clip(z + Dz*q, 0.0, D_)
                else:
                    al = clip(z + pos(U_ - z)*p, 0.0, U_); be = z*q
                    empty = empty | ((l*al).lo > 1)
                    if case == 'P2': al, be = be, al
                x, y = B.one_minus(l*al), B.one_minus(l*be); ab = al*be; xy = x*y
                q3 = xy + ab; q2 = q3 + e*(al*y); q1 = meet(q2 + e*(x*be), xy + e*(al + be) + ab*(1 - 2*el)); q1 = FI(np.maximum(q1.lo, 0.0), q1.hi)
                Y = mix(tau, nnl(dn(V2.f_lower(q1, k*e1, g*c1, g).lo + dec(q3, k.lo, (g*c3).lo, g))), dec(q2, k.lo, (g*c2).lo, g))
                Lh = P(np.clip(l.hi, 1e-290, 1.0)); mt = up(margin*np.minimum(B.exp(2*(P(dn(1 - g.hi))*B.log(Lh))).hi, 1.0))
                X = nnl(dn(nnl(Y) - mt))
            code[X > 0] = 4
        code[G > 0] = 2; code[empty] = 5
    return code, nnl(G), X

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('case', choices=sorted(ROOT)); ap.add_argument('name'); ap.add_argument('outdir')
    ap.add_argument('--maxboxes', type=int, default=20000000); ap.add_argument('--margin', type=float, default=0.03125); ap.add_argument('--batch', type=int, default=20000)
    ap.add_argument('--g', type=float, nargs=2); ap.add_argument('--save', action='store_true')
    a = ap.parse_args(); R = [list(q) for q in ROOT[a.case]]
    if a.g: assert R[0][0] <= a.g[0] < a.g[1] <= R[0][1]; R[0] = a.g
    lo0 = np.array([float(q[0]) for q in R]); hi0 = np.array([float(q[1]) for q in R]); D = len(lo0)
    os.makedirs(a.outdir, exist_ok=True); lf = open(os.path.join(a.outdir, a.name + '.log'), 'w')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    log(f"CO run {a.name}: case {a.case} box lo={lo0.tolist()} hi={hi0.tolist()} maxboxes={a.maxboxes} margin={a.margin}")
    T = time.time(); st = [(lo0[None], hi0[None], np.zeros(1, int))]; nev = 0; nc = np.zeros(6, int); dm = 0; OL, OH, LV = [], [], []
    fix = lambda z: np.nan_to_num(z, nan=-1e300, neginf=-1e300, posinf=1e300)
    while st:
        lo, hi, dep = st.pop()
        if nev + (2*D + 1)*len(lo) > a.maxboxes:
            for l, h, _ in st + [(lo, hi, dep)]: OL.append(l); OH.append(h)
            break
        code, ns, X = evaluate(a.case, lo, hi, a.margin); nev += len(lo); dm = max(dm, int(dep.max())); nc += np.bincount(code, minlength=6); ok = code > 0
        if a.save: LV.append((lo[ok], hi[ok], code[ok].astype(np.int8)))
        lo, hi, dep, ns, X = lo[~ok], hi[~ok], dep[~ok], fix(ns[~ok]), fix(X[~ok])
        sk = dep >= 150
        if sk.any(): OL.append(lo[sk]); OH.append(hi[sk]); lo, hi, dep, ns, X = lo[~sk], hi[~sk], dep[~sk], ns[~sk], X[~sk]
        if not len(lo): continue
        wd = (hi - lo)/(hi0 - lo0); r = np.arange(len(lo)); k = np.argmax(wd, 1); gn = np.empty((len(lo), D)); gx = gn.copy()
        for j in range(D):
            l2, h2 = lo.copy(), hi.copy(); m = 0.5*(lo[:, j] + hi[:, j]); l2[:, j] = m; h2[:, j] = m
            _, q1, q2 = evaluate(a.case, l2, h2, a.margin); gn[:, j], gx[:, j] = fix(q1), fix(q2)
        nev += D*len(lo); useX = (dep % 2 == 1) & (a.case[0] in 'RPQ')
        for sel, gg, bs in ((~useX, gn, ns), (useX, gx, X)):
            b = np.argmax(gg, 1); use = sel & (gg[r, b] > bs + 1e-9) & (wd[r, b] > 1e-4*wd.max(1)); k = np.where(use, b, k)
        mid = 0.5*(lo[r, k] + hi[r, k]); h1, l2 = hi.copy(), lo.copy(); h1[r, k] = mid; l2[r, k] = mid
        NL, NH, ND = np.concatenate([lo, l2]), np.concatenate([h1, hi]), np.concatenate([dep + 1]*2)
        for i in range(0, len(NL), a.batch): st.append((NL[i:i+a.batch], NH[i:i+a.batch], ND[i:i+a.batch]))
    OL = np.concatenate(OL) if OL else np.empty((0, D)); OH = np.concatenate(OH) if OH else np.empty((0, D))
    log(f"  {nev} evaluations, depth {dm}, certified: empty {nc[5]}, F<=0 {nc[1]}, NS {nc[2]}, X>margin {nc[4]}; OPEN {len(OL)} boxes, "
        f"volume fraction {float(np.prod((OH-OL)/(hi0-lo0),1).sum()):.3e}, {time.time()-T:.1f}s")
    if len(OL): log("     hull of open: " + "  ".join(f"[{OL[:,j].min():.4g},{OH[:,j].max():.4g}]" for j in range(D)))
    log(f"CO VERDICT {'CERTIFIED' if len(OL) == 0 else 'NOT CERTIFIED'}: open boxes {len(OL)}")
    if a.save and len(OL) == 0:
        np.savez_compressed(os.path.join(a.outdir, a.name + '_leaves.npz'), lo=np.concatenate([q[0] for q in LV]), hi=np.concatenate([q[1] for q in LV]), code=np.concatenate([q[2] for q in LV]))
if __name__ == '__main__': main()
