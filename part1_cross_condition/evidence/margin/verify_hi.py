"""MARGIN verifier for gamma in [1/2, 0.95] and every tau, eta, rho < tau eta^2: proves X/(S gamma) > kappa/4.  Adapted from mid_gamma/as_run.
eta^(-2k) >= 1, so X^ > kappa/4 is enough.  NS excludes a saddle and needs no margin.  Below, "X > 0" in B and C now means X^ > kappa/4.
Units: rho = eta^2 om, delta = 1 - s = eta u, 1 - x = eta al, 1 - y = eta be, k = 1 - gamma (as in low_gamma/verify_low.py).
F_R = eta^(1-2k) F, G_R = eta^(-2k) G, X/(S gamma) = eta^(-2k) X^, G = s E - eta (2 gamma - 1) F.  All statements are for F > 0.
The first term of G is NEGATIVE here, so E > 0 is NOT enough: only G > 0 ("NS") excludes a saddle.  F, E, G are tau (..)_a + (1-2 tau) (..)_b.
Corner K: om <= k/4 and u <= k/4.  There A^(1+k) G_a > 0 and Q^(1+k) G_b > 0 (so NS for every tau).  Coordinates (gamma, eta, b, h): u = b h, om s^2 = b^2 (1 - h^2).
Outside the corner (om > k/4 or u > k/4):
  B1, B2  eta >= E0: NS or X > 0 at (s w, c) / (c, s w), c in [0, 1].                (gamma, tau, eta, om, s, w, c)
  C1, C2  eta <= E0, u <= UF: NS or X > 0 for max(al, be) in [u, UF]; one of al, be is u + (UF-u) v, the other UF c.  (gamma, tau, eta, om, u, v, c)
  (max(al, be) >= UF = 1: X/(S gamma) > gamma (1-eta) - k tau/max(al,be) >= 0.9 gamma - k/2 - 1e-15 = 0.9 - 1.4 k - 1e-15 > k/4, far lemma.)
Codes: 5 empty (om > tau, or inside the corner, or outside K's region), 1 F <= 0, 2 NS, 4 X^ > k/4, 6 X/(S gamma) > k/4 by the cooperative bound
  X/(S gamma) > Q1^(-k) [gamma (1+rho-eta) - k (tau - om)/Z1], Q1 <= 1   (lem:farlow).
Run: python -I verify_hi.py CASE NAME OUTDIR [--g LO HI] [--maxboxes N] [--save]"""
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
E0, UF, GL, GH, BMAX = 0.1, 1.0, 0.5, 0.95, 0.45
dn, up = V1._dn, V1._up
P = lambda v: FI(v, v)
pos = lambda x: FI(np.maximum(x.lo, 0.0), np.maximum(x.hi, 0.0))
clip = lambda x, a, b: FI(np.clip(x.lo, a, b), np.clip(x.hi, a, b))
def meet(a, b): return FI(np.maximum(a.lo, b.lo), np.minimum(a.hi, b.hi))
def sq(x):
    m = np.maximum(np.abs(x.lo), np.abs(x.hi)); n = np.where((x.lo <= 0) & (x.hi >= 0), 0.0, np.minimum(np.abs(x.lo), np.abs(x.hi)))
    return FI(np.maximum(dn(n*n), 0.0), up(m*m))
def pw(Y, e): return B.exp(e*B.log(Y))
nnl = lambda a: np.where(np.isnan(a), -np.inf, a)
def mix(tau, la, lb):
    out = np.full_like(la, np.inf)
    with np.errstate(all='ignore'):
        for t in (tau.lo, tau.hi):
            T = P(t); th = pos(1 - 2*T); z = np.zeros_like(t)
            p1 = np.where(T.lo == 0, z, (T*P(la)).lo); p2 = np.where(th.hi == 0, z, (th*P(lb)).lo)
            out = np.minimum(out, nnl(dn(p1 + p2)))
    return out
def core(g, tau, eta, om, s, u):
    k = 1 - g; rho = eta*eta*om; eo = eta*om; om1 = B.one_minus(eo); s2 = sq(s); u2 = sq(u)
    A = om*s2 + 2*(s*u) + u2; Bq = om*s2 + u2; Q = om*s2 + s*u + u2
    M = s*om1 + B.one_minus(eta)*u; V = s*om1 + u; m3 = u - eo*s; Qu = s*(1 - 2*eo) + (2 - eta)*u
    c1 = rho + (1 - 2*eta); c2 = rho + B.one_minus(eta); c3 = 1 + rho
    Ap, Bp, Qp = pw(A, -k), pw(Bq, -k), pw(Q, -k)
    Fa = M*Ap + m3*Bp; Fb = V*Qp; x = clip(sq(m3)/Bq, 0.0, np.inf); h = eta*pos(2*g - 1)
    # G_a = A^-k [s (2 k M^2/A - c1) - h M] - B^-k [s (c3 - 2 k x) + h m3],  G_b = Q^-k [s (k V Qu/Q - c2) - h V]
    Ga = Ap*(s*(2*(k*sq(M))/A - c1) - h*M) - Bp*(s*(c3 - 2*(k*x)) + h*m3); Gb = Qp*(s*(k*(V*Qu)/Q - c2) - h*V)
    return mix(tau, Fa.lo, Fb.lo), -mix(tau, -Fa.hi, -Fb.hi), mix(tau, Ga.lo, Gb.lo), (c1, c2, c3)
def xhat(g, tau, eta, om, Flo, cs, x, y, al, be, cfac):
    k = 1 - g; c1, c2, c3 = cs; xy = x*y; ab = al*be
    Z3 = om*xy + ab; Z2 = Z3 + al*y; Z1 = meet(Z2 + x*be, om*xy + (al + be) + (1 - 2*eta)*ab); Z1 = FI(np.maximum(Z1.lo, 0.0), Z1.hi)
    f1 = V2.f_lower(Z1, -(k*B.one_minus(om)), g*c1, g).lo
    def dec(Z, a, b):
        q = P(np.maximum(Z.hi, 1e-290)); L = B.log(q)
        return nnl((P(np.maximum(a.lo, 0.0))*B.exp((g - 2)*L) + P(np.maximum(b.lo, 0.0))*B.exp((g - 1)*L)).lo)
    f2, f3 = dec(Z2, k*om, g*c2), dec(Z3, k*om, g*c3)
    with np.errstate(all='ignore'):
        ct = dn(dn(np.maximum(dn(eta.lo*g.lo), 0.0)*np.maximum(Flo, 0.0))*cfac); ct = np.where(np.isfinite(ct), np.maximum(ct, 0.0), 0.0)
        km = up(up(1 - g.lo)*0.25)                           # >= kappa/4 on the box
        coop = (g*c2 - P(km))*Z1 - k*pos(tau - om)           # > 0 everywhere on the box => X/(S gamma) > kappa/4
        return nnl(dn(dn(mix(tau, nnl(dn(f1 + f3)), f2) + ct) - km)), nnl(coop.lo)
def cfac_sw(g, s, w, y):                                     # s^(1-2g) (s w y)^(-k) = s^-g (w y)^-k, decreasing in s, w, y (any g in (0,1))
    S = P(np.clip(s.hi, 1e-290, 1.0)); W = P(np.clip(up(w.hi*y.hi), 1e-290, 1.0))
    return np.maximum(B.exp(-(g*B.log(S)) - (1 - g)*B.log(W)).lo, 0.0)
ROOT = {'K': [(GL, GH), (0, 1), (0, BMAX), (0, 1)],
        'B1': [(GL, GH), (0, .5), (E0, 1), (0, .5), (0, 1), (0, 1), (0, 1)], 'C1': [(GL, GH), (0, .5), (0, E0), (0, .5), (0, UF), (0, 1), (0, 1)]}
ROOT['B2'] = ROOT['B1']; ROOT['C2'] = ROOT['C1']
def evaluate(case, lo, hi):
    V = [FI(lo[:, i], hi[:, i]) for i in range(lo.shape[1])]; n = len(lo); code = np.zeros(n, int); X = np.full(n, -np.inf)
    with np.errstate(all='ignore'):
        if case == 'K':
            g, eta, b, h = V; k = 1 - g; k4 = up(k.hi*0.25); u = b*h; s = clip(1 - eta*u, 0.5, 1.0); h1 = pos(1 - sq(h))
            om = sq(b)*h1/sq(s); empty = (om.lo > k4) | (u.lo > k4); om = FI(om.lo, np.minimum(om.hi, k4)); u = FI(u.lo, np.minimum(u.hi, k4))
            rho = eta*eta*om; om1 = B.one_minus(eta*om); c1 = rho + (1 - 2*eta); c2 = rho + B.one_minus(eta)
            sh = 2*(s*h); A = b*(b + sh); Q = b*(b + s*h); M = s*om1 + B.one_minus(eta)*u; W = s*om1 + u; Qu = s*(1 - 2*(eta*om)) + (2 - eta)*u
            def pz(Y, e):
                L = P(np.maximum(Y.lo, 1e-290)); H = P(np.maximum(Y.hi, 1e-290))
                return FI(np.where(Y.lo > 1e-290, pw(L, e).lo, 0.0), pw(H, e).hi)
            mb = h - eta*b*h1/s; hh = eta*pos(2*g - 1); R = pz(pos(b + sh), 2*k)*pz(pos(A), g)                    # R = (A/B)^k A
            # A^(1+k) G_a = s [2 k M^2 - c1 A - R (c3 - 2k (m/b)^2)] - hh [M A + m R],  m = b (m/b)
            TA = s*(2*(k*sq(M)) - c1*A - R*((1 + rho) - 2*(k*sq(mb)))) - hh*(M*A + (b*mb)*R)
            TQ = s*(k*(W*Qu) - c2*Q) - hh*(W*Q)
            T = np.minimum(TA.lo, TQ.lo); code[T > 0] = 2; code[empty] = 5
            return code, nnl(T), X
        g, tau, eta, om, z = V[:5]; k = 1 - g; k4 = dn(dn(1 - g.hi)*0.25)
        if case[0] == 'C': u = z; s = B.one_minus(eta*u)
        else: s = z; u = B.one_minus(s)/eta; u = FI(np.maximum(u.lo, 0.0), u.hi)
        empty = (om.lo > tau.hi) | ((om.hi <= k4) & (u.hi <= k4))
        Flo, Fhi, Glo, cs = core(g, tau, eta, om, s, u); p, q = V[5], V[6]; d = B.one_minus(s)
        if case[0] == 'B':
            sm = clip(s*p, 0.0, 1.0); asm = clip(d + s*B.one_minus(p), 0.0, 1.0); bg, abg = q, B.one_minus(q)
            cf = cfac_sw(g, s, p, bg); asm, abg = asm/eta, abg/eta; x, y, al, be = (sm, bg, asm, abg) if case[1] == '1' else (bg, sm, abg, asm)
        else:
            be = clip(u + pos(UF - u)*p, 0.0, UF); al = clip(UF*q, 0.0, UF)
            if case == 'C2': al, be = be, al
            x, y = B.one_minus(eta*al), B.one_minus(eta*be); cf = np.ones(n)   # gamma >= 1/2: s^(1-2g) >= 1 and (xy)^(-k) >= 1
        X, coop = xhat(g, tau, eta, om, Flo, cs, x, y, al, be, cf)
        code[coop > 0] = 6; code[X > 0] = 4; code[Glo > 0] = 2; code[Fhi <= 0] = 1; code[empty] = 5
    return code, nnl(Glo), X
def main():
    ap = argparse.ArgumentParser(); ap.add_argument('case', choices=sorted(ROOT)); ap.add_argument('name'); ap.add_argument('outdir')
    ap.add_argument('--maxboxes', type=int, default=20000000); ap.add_argument('--batch', type=int, default=20000); ap.add_argument('--g', type=float, nargs=2)
    ap.add_argument('--t', type=float, nargs=2); ap.add_argument('--save', action='store_true'); a = ap.parse_args()
    R = [list(q) for q in ROOT[a.case]]
    if a.g: assert R[0][0] <= a.g[0] < a.g[1] <= R[0][1]; R[0] = a.g
    if a.t: assert a.case != 'K' and 0 <= a.t[0] < a.t[1] <= .5; R[1] = a.t
    lo0 = np.array([float(q[0]) for q in R]); hi0 = np.array([float(q[1]) for q in R]); D = len(lo0); assert lo0[0] >= 0.5 and hi0[0] <= GH
    os.makedirs(a.outdir, exist_ok=True); lf = open(os.path.join(a.outdir, a.name + '.log'), 'w')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    log(f"HI run {a.name}: case {a.case} box lo={lo0.tolist()} hi={hi0.tolist()} maxboxes={a.maxboxes}")
    T = time.time(); st = [(lo0[None], hi0[None], np.zeros(1, int))]; nev = 0; nc = np.zeros(7, int); dm = 0; OL, OH, LV = [], [], []
    fix = lambda z: np.nan_to_num(z, nan=-1e300, neginf=-1e300, posinf=1e300)
    while st:
        lo, hi, dep = st.pop()
        if nev + (D + 1)*len(lo) > a.maxboxes:
            for l, h, _ in st + [(lo, hi, dep)]: OL.append(l); OH.append(h)
            break
        code, ns, X = evaluate(a.case, lo, hi); nev += len(lo); dm = max(dm, int(dep.max())); nc += np.bincount(code, minlength=7); ok = code > 0
        if a.save: LV.append((lo[ok], hi[ok], code[ok].astype(np.int8)))
        lo, hi, dep, ns, X = lo[~ok], hi[~ok], dep[~ok], fix(ns[~ok]), fix(X[~ok])
        sk = dep >= 150
        if sk.any(): OL.append(lo[sk]); OH.append(hi[sk]); lo, hi, dep, ns, X = lo[~sk], hi[~sk], dep[~sk], ns[~sk], X[~sk]
        if not len(lo): continue
        wd = (hi - lo)/(hi0 - lo0); r = np.arange(len(lo)); kk = np.argmax(wd, 1); gn = np.empty((len(lo), D)); gx = gn.copy()
        for j in range(D):
            l2, h2 = lo.copy(), hi.copy(); m = 0.5*(lo[:, j] + hi[:, j]); l2[:, j] = m; h2[:, j] = m
            _, q1, q2 = evaluate(a.case, l2, h2); gn[:, j], gx[:, j] = fix(q1), fix(q2)
        nev += D*len(lo); useX = (dep % 2 == 1) & (a.case != 'K')
        for sel, gg, bs in ((~useX, gn, ns), (useX, gx, X)):
            b = np.argmax(gg, 1); use = sel & (gg[r, b] > bs + 1e-9) & (wd[r, b] > 1e-4*wd.max(1)); kk = np.where(use, b, kk)
        mid = 0.5*(lo[r, kk] + hi[r, kk]); h1, l2 = hi.copy(), lo.copy(); h1[r, kk] = mid; l2[r, kk] = mid
        NL, NH, ND = np.concatenate([lo, l2]), np.concatenate([h1, hi]), np.concatenate([dep + 1]*2)
        for i in range(0, len(NL), a.batch): st.append((NL[i:i+a.batch], NH[i:i+a.batch], ND[i:i+a.batch]))
    OL = np.concatenate(OL) if OL else np.empty((0, D)); OH = np.concatenate(OH) if OH else np.empty((0, D))
    log(f"  {nev} evaluations, depth {dm}, certified: empty {nc[5]}, F<=0 {nc[1]}, NS {nc[2]}, X>0 {nc[4]}, coop {nc[6]}; OPEN {len(OL)} boxes, "
        f"volume fraction {float(np.prod((OH-OL)/(hi0-lo0),1).sum()):.3e}, {time.time()-T:.1f}s")
    if len(OL): log("     hull of open: " + "  ".join(f"[{OL[:,j].min():.4g},{OH[:,j].max():.4g}]" for j in range(D)))
    log(f"HI VERDICT {'CERTIFIED' if len(OL) == 0 else 'NOT CERTIFIED'}: open boxes {len(OL)}")
    if a.save and len(OL) == 0:
        np.savez_compressed(os.path.join(a.outdir, a.name + '_leaves.npz'), lo=np.concatenate([q[0] for q in LV]), hi=np.concatenate([q[1] for q in LV]), code=np.concatenate([q[2] for q in LV]))
if __name__ == '__main__': main()
