"""MARGIN version (constants G0 = 0.12, ET0 = 0.08, SL = 0.43; run with --margin 0.03125).
Far points (gamma >= G0, eta <= ET0, max(al, be) >= UF = 6.4): X/(S gamma) > gamma (1-eta) - k tau/UF >= 0.1104 - 0.44/6.4 - 1e-15 > 1/32.
Verifier for gamma in (0, 1/2] (boxes include gamma = 0).  Units: rho = eta^2 om, delta = 1 - s = eta u, 1 - x = eta al, 1 - y = eta be.
F_R = eta^(1-2k) F, G_R = eta^(-2k) G, X/(S gamma) = eta^(-2k) X^, G = eta (1-2 gamma) F + s E, E = -dF/du; k = 1 - gamma.
Every statement below is for F > 0 (that is, C > 0).  F, E, G are tau (..)_a + (1-2 tau) (..)_b.
Cases ("NS" = no saddle: E > 0 or G > 0):
  N1  NS for om <= OM0 and om s^2 + u^2 <= 1/16, gamma <= 1/2.  Coordinates (gamma, eta, b, h): u = b h, om s^2 = b^2 (1 - h^2).
      Both A^(1+k) E_a > 0 and Q^(1+k) E_b > 0 are proved, so E > 0 for every tau.
  N2  NS for om <= OM0, eta >= ET0, om s^2 + u^2 >= 1/16.            (gamma, tau, eta, om, s)
  N3  NS for om <= OM0, eta <= ET0, u <= 7, om s^2 + u^2 >= 1/16.    (gamma, tau, eta, om, u)
  N4  NS for gamma <= G0, om >= OM0, eta <= ET0, u <= 7.            (gamma, tau, eta, om, u)
  N5  NS for gamma <= G0, eta <= ET0, u >= 7.                       (gamma, tau, om, delta, v), v = 1/u, eta = delta v
  N6  NS for gamma <= G0, om >= OM0, eta >= ET0, s <= SL.           (gamma, tau, eta, om, s)
  A1, A2  gamma <= G0, om >= OM0, eta >= ET0, s >= SL: NS or X > M at the point with one coordinate s w and the other s + (1-s) c.
          A1: x = s w;  A2: y = s w.                                (gamma, tau, eta, om, s, w, c)
  A3  same, at x = s - (s-SL) p, y = s - (s-SL) q  (the square).    (gamma, tau, eta, om, s, p, q)
  B1, B2  gamma >= G0, om >= OM0, eta >= ET0: NS or X > M at (s w, c) / (c, s w), c in [0, 1].
  C1, C2  gamma >= G0, om >= OM0, eta <= ET0, u <= UF: NS or X > M; one of al, be is u + (UF-u) v, the other is UF c.
          (gamma, tau, eta, om, u, v, c)
"Empty" boxes: om > tau on the whole box, or outside the region named in the case.
Here "X > M" means X/(S gamma) > M = --margin, tested as X^ > M (sup eta)^(2 inf k); the returned X bound is inf X^ minus that.  Arithmetic: cap/verify_p1.py with the NaN-safe logarithm.
Run: python -I verify_lo.py CASE NAME OUTDIR [--g G0LO G1HI] [--maxboxes N] [--margin M] [--save]"""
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
OM0, ET0, SL, G0, UF, U7 = 0.1, 0.08, 0.43, 0.12, 6.4, 7.0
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

def core(g, tau, eta, om, s, u):
    k = 1 - g; rho = eta*eta*om; eo = eta*om; om1 = B.one_minus(eo); s2 = sq(s); u2 = sq(u)
    A = om*s2 + 2*(s*u) + u2; Bq = om*s2 + u2; Q = om*s2 + s*u + u2
    M = s*om1 + B.one_minus(eta)*u; V = s*om1 + u; m3 = u - eo*s; Qu = s*(1 - 2*eo) + (2 - eta)*u
    c1 = rho + (1 - 2*eta); c2 = rho + B.one_minus(eta); c3 = 1 + rho
    Ap, Bp, Qp = pw(A, -k), pw(Bq, -k), pw(Q, -k)
    Fa = M*Ap + m3*Bp; Fb = V*Qp
    x = clip(sq(m3)/Bq, 0.0, np.inf)
    Ea = Ap*(2*(k*sq(M))/A - c1) - Bp*(c3 - 2*(k*x)); Eb = Qp*(k*(V*Qu)/Q - c2)
    Flo = mix(tau, Fa.lo, Fb.lo); Fhi = -mix(tau, -Fa.hi, -Fb.hi)
    Elo = mix(tau, Ea.lo, Eb.lo)
    ga = eta*pos(1 - 2*g)                                    # G = ga F + s E, and F >= max(F.lo, 0) where it matters
    Glo = mix(tau, (ga*Fa + s*Ea).lo, (ga*Fb + s*Eb).lo)
    G2 = nnl(dn((ga*P(np.maximum(Flo, 0.0))).lo + (s*P(Elo)).lo))
    return Flo, Fhi, Elo, np.fmax(Glo, G2), (c1, c2, c3)

def xhat(g, tau, eta, om, Flo, cs, x, y, al, be, cfac):
    """Lower bound of X^; cfac = lower bound of s^(1-2 gamma) (x y)^(-k)."""
    k = 1 - g; c1, c2, c3 = cs; xy = x*y; ab = al*be
    Z3 = om*xy + ab; Z2 = Z3 + al*y; Z1 = meet(Z2 + x*be, om*xy + (al + be) + (1 - 2*eta)*ab)
    Z1 = FI(np.maximum(Z1.lo, 0.0), Z1.hi)
    f1 = V2.f_lower(Z1, -(k*B.one_minus(om)), g*c1, g).lo
    def dec(Z, a, b):                                        # a, b >= 0: decreasing in Z, so use sup Z
        q = P(np.maximum(Z.hi, 1e-290)); L = B.log(q)
        return nnl((P(np.maximum(a.lo, 0.0))*B.exp((g - 2)*L) + P(np.maximum(b.lo, 0.0))*B.exp((g - 1)*L)).lo)
    f2, f3 = dec(Z2, k*om, g*c2), dec(Z3, k*om, g*c3)
    with np.errstate(all='ignore'):
        ct = dn(dn(np.maximum(dn(eta.lo*g.lo), 0.0)*np.maximum(Flo, 0.0))*cfac)
        ct = np.where(np.isfinite(ct), np.maximum(ct, 0.0), 0.0)
        return nnl(dn(mix(tau, nnl(dn(f1 + f3)), f2) + ct))

def cfac_sw(g, s, w, y):                                     # s^(1-2g) (s w y)^(-k) = s^-g (w y)^-k, decreasing in s, w, y
    S = P(np.clip(s.hi, 1e-290, 1.0)); W = P(np.clip(up(w.hi*y.hi), 1e-290, 1.0))
    return np.maximum(B.exp(-(g*B.log(S)) - (1 - g)*B.log(W)).lo, 0.0)

ROOT = {'N1': [(0, .5), (0, 1), (0, .25), (0, 1)],
        'N2': [(0, .5), (0, .5), (ET0, 1), (0, OM0), (0, 1)], 'N3': [(0, .5), (0, .5), (0, ET0), (0, OM0), (0, U7)],
        'N4': [(0, G0), (OM0, .5), (0, ET0), (OM0, .5), (0, U7)], 'N5': [(0, G0), (0, .5), (0, .5), (0, 1), (0, .143)],
        'N6': [(0, G0), (OM0, .5), (ET0, 1), (OM0, .5), (0, SL)],
        'A1': [(0, G0), (OM0, .5), (ET0, 1), (OM0, .5), (SL, 1), (0, 1), (0, 1)],
        'B1': [(G0, .5), (OM0, .5), (ET0, 1), (OM0, .5), (0, 1), (0, 1), (0, 1)],
        'C1': [(G0, .5), (OM0, .5), (0, ET0), (OM0, .5), (0, UF), (0, 1), (0, 1)]}
for a, b in (('A2', 'A1'), ('A3', 'A1'), ('B2', 'B1'), ('C2', 'C1')): ROOT[a] = ROOT[b]

def evaluate(case, lo, hi, margin=0.0):
    """codes: 5 empty, 1 F <= 0, 2 NS, 4 X/(S gamma) > margin; returns (code, NS bound, X^ bound minus M sup eta^(2k))."""
    V = [FI(lo[:, i], hi[:, i]) for i in range(lo.shape[1])]; n = len(lo); code = np.zeros(n, int); X = np.full(n, -np.inf)
    with np.errstate(all='ignore'):
        if case == 'N1':
            g, eta, b, h = V; k = 1 - g; u = b*h; s = clip(1 - eta*u, 0.5, 1.0); h1 = pos(1 - sq(h))       # u <= 1/4 here
            om = sq(b)*h1/sq(s); empty = om.lo > OM0; om = FI(om.lo, np.minimum(om.hi, OM0)); rho = eta*eta*om; om1 = B.one_minus(eta*om)
            c1 = rho + (1 - 2*eta); c2 = rho + B.one_minus(eta); sh = 2*(s*h); A = b*(b + sh); Q = b*(b + s*h)
            M = s*om1 + B.one_minus(eta)*u; W = s*om1 + u; Qu = s*(1 - 2*(eta*om)) + (2 - eta)*u
            def pz(Y, e):                                    # Y^e for Y >= 0, e > 0 (Y may touch 0)
                L = P(np.maximum(Y.lo, 1e-290)); H = P(np.maximum(Y.hi, 1e-290))
                return FI(np.where(Y.lo > 1e-290, pw(L, e).lo, 0.0), pw(H, e).hi)
            br = (1 + rho) - 2*(k*sq(h - eta*b*h1/s))
            TA = 2*(k*sq(M)) - c1*A - pz(pos(b + sh), 2*k)*pz(pos(A), FI(g.lo, g.hi))*br
            TQ = k*(W*Qu) - c2*Q
            # A^(1-k) = A^gamma: at gamma = 0 it is <= 1 for A <= 1; pz's lower bound 0 and upper bound sup^gamma are both valid
            E = np.minimum(TA.lo, TQ.lo); code[E > 0] = 2; code[empty] = 5
            return code, nnl(E), X
        if case == 'N5':
            g, tau, om, d, v = V; k = 1 - g; eta = d*v; s = B.one_minus(d); empty = (om.lo > tau.hi) | (eta.lo > ET0)
            eta = FI(np.maximum(eta.lo, 0.0), np.minimum(eta.hi, ET0)); rho = eta*eta*om; om1 = B.one_minus(eta*om)
            sv = s*v; osv = om*sq(sv); A = osv + 2*sv + 1; Bq = osv + 1; Q = osv + sv + 1       # divided by u^2
            M = sv*om1 + B.one_minus(eta); W = sv*om1 + 1; m3 = 1 - eta*om*sv; Qu = sv*(1 - 2*(eta*om)) + (2 - eta)
            c1 = rho + (1 - 2*eta); c2 = rho + B.one_minus(eta); Ap, Bp, Qp = pw(A, -k), pw(Bq, -k), pw(Q, -k)
            Ea = Ap*(2*(k*sq(M))/A - c1) - Bp*(1 + rho - 2*(k*(sq(m3)/Bq))); Eb = Qp*(k*(W*Qu)/Q - c2)                  # u^(2k) E
            E = mix(tau, Ea.lo, Eb.lo); code[E > 0] = 2; code[empty] = 5
            return code, E, X
        g, tau, eta, om, fifth = V[:5]
        if case in ('N3', 'N4', 'C1', 'C2'): u = fifth; s = B.one_minus(eta*u)
        else: s = fifth; u = B.one_minus(s)/eta; u = FI(np.maximum(u.lo, 0.0), u.hi)
        Flo, Fhi, Elo, Glo, cs = core(g, tau, eta, om, s, u)
        empty = om.lo > tau.hi
        if case in ('N2', 'N3'): empty = empty | ((om*sq(s) + sq(u)).hi < 0.0625)
        ns = np.fmax(nnl(Elo), nnl(Glo))
        if case[0] != 'N':
            p, q = V[5], V[6]; d = B.one_minus(s)
            if case[0] in 'AB' and case != 'A3':
                sm = clip(s*p, 0.0, 1.0); asm = clip(d + s*B.one_minus(p), 0.0, 1.0)
                if case[0] == 'A': cq = B.one_minus(q); abg = clip(d*cq, 0.0, 1.0); bg = clip(B.one_minus(abg), 0.0, 1.0)
                else: bg, abg = q, B.one_minus(q)
                cf = cfac_sw(g, s, p, bg); asm, abg = asm/eta, abg/eta
                x, y, al, be = (sm, bg, asm, abg) if case[1] == '1' else (bg, sm, abg, asm)
            elif case == 'A3':
                L = pos(s - SL); ax, ay = clip(d + L*p, 0.0, 1.0), clip(d + L*q, 0.0, 1.0); x, y = B.one_minus(ax), B.one_minus(ay); al, be = ax/eta, ay/eta
                S1 = P(np.clip(s.lo, 1e-290, 1.0)); cf = np.maximum(dn(np.maximum(pw(S1, pos(1 - 2*g)).lo, 0.0)*np.maximum(pw(P(np.clip((x*y).hi, 1e-290, 1.0)), g - 1).lo, 0.0)), 0.0)
            else:
                be = u + pos(UF - u)*p; be = clip(be, 0.0, UF); al = clip(UF*q, 0.0, UF)
                if case == 'C2': al, be = be, al
                x, y = B.one_minus(eta*al), B.one_minus(eta*be)
                cf = np.ones(n)                              # gamma <= 1/2: s^(1-2g) (xy)^-k >= s^(1-2g) >= s, used below
                cf = np.maximum(dn(cf*np.maximum(s.lo, 0.0)), 0.0)
            X = xhat(g, tau, eta, om, Flo, cs, x, y, al, be, cf)
            # X/(S gamma) = eta^(-2k) X^, so X^ > M eta^(2k) is what is needed; eta^(2k) <= (sup eta)^(2 inf k)
            Hh = P(np.clip(eta.hi, 1e-290, 1.0)); mt = up(margin*np.minimum(B.exp(2*(P(np.maximum(dn(1 - g.hi), 0.0))*B.log(Hh))).hi, 1.0))
            X = nnl(dn(X - mt)); code[X > 0] = 4
        code[ns > 0] = 2; code[Fhi <= 0] = 1; code[empty] = 5
    return code, ns, X

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('case', choices=sorted(ROOT)); ap.add_argument('name'); ap.add_argument('outdir')
    ap.add_argument('--maxboxes', type=int, default=20000000); ap.add_argument('--margin', type=float, default=0.03125); ap.add_argument('--batch', type=int, default=20000)
    ap.add_argument('--g', type=float, nargs=2); ap.add_argument('--t', type=float, nargs=2); ap.add_argument('--e', type=float, nargs=2); ap.add_argument('--save', action='store_true')
    a = ap.parse_args(); R = [list(q) for q in ROOT[a.case]]
    for j, q in ((0, a.g), (1, a.t), (2, a.e)):
        if q: assert a.case[0] != 'N' and R[j][0] <= q[0] < q[1] <= R[j][1]; R[j] = q
    lo0 = np.array([float(q[0]) for q in R]); hi0 = np.array([float(q[1]) for q in R]); D = len(lo0)
    os.makedirs(a.outdir, exist_ok=True); lf = open(os.path.join(a.outdir, a.name + '.log'), 'w')
    def log(m): print(m, flush=True); lf.write(m + '\n'); lf.flush()
    log(f"LO run {a.name}: case {a.case} box lo={lo0.tolist()} hi={hi0.tolist()} maxboxes={a.maxboxes} margin={a.margin}")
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
        nev += D*len(lo); useX = (dep % 2 == 1) & (a.case[0] != 'N')
        for sel, gg, bs in ((~useX, gn, ns), (useX, gx, X)):
            b = np.argmax(gg, 1); use = sel & (gg[r, b] > bs + 1e-9) & (wd[r, b] > 1e-4*wd.max(1)); k = np.where(use, b, k)
        mid = 0.5*(lo[r, k] + hi[r, k]); h1, l2 = hi.copy(), lo.copy(); h1[r, k] = mid; l2[r, k] = mid
        NL, NH, ND = np.concatenate([lo, l2]), np.concatenate([h1, hi]), np.concatenate([dep + 1]*2)
        for i in range(0, len(NL), a.batch): st.append((NL[i:i+a.batch], NH[i:i+a.batch], ND[i:i+a.batch]))
    OL = np.concatenate(OL) if OL else np.empty((0, D)); OH = np.concatenate(OH) if OH else np.empty((0, D))
    log(f"  {nev} evaluations, depth {dm}, certified: empty {nc[5]}, F<=0 {nc[1]}, NS {nc[2]}, X>margin {nc[4]}; OPEN {len(OL)} boxes, "
        f"volume fraction {float(np.prod((OH-OL)/(hi0-lo0),1).sum()):.3e}, {time.time()-T:.1f}s")
    if len(OL): log("     hull of open: " + "  ".join(f"[{OL[:,j].min():.4g},{OH[:,j].max():.4g}]" for j in range(D)))
    log(f"LO VERDICT {'CERTIFIED' if len(OL) == 0 else 'NOT CERTIFIED'}: open boxes {len(OL)}")
    if a.save and len(OL) == 0:
        np.savez_compressed(os.path.join(a.outdir, a.name + '_leaves.npz'), lo=np.concatenate([q[0] for q in LV]), hi=np.concatenate([q[1] for q in LV]), code=np.concatenate([q[2] for q in LV]))
if __name__ == '__main__': main()
