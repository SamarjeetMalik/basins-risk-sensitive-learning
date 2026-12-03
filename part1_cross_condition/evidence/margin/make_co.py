# verify_co.py = the arithmetic helpers and the search loop of the frozen low_gamma verifier, with new cases.
s = open('as_run/margin/verify_lo.py').read()
i0, i1 = s.index('import sys, os, time, argparse'), s.index('OM0, ET0, SL, G0')
j0, j1 = s.index('dn, up = V1._dn'), s.index('def core(')
m0 = s.index('def main():')
head = '''"""MARGIN verifier for rho >= tau eta^2 and gamma in [0, 3/32]: X/(S gamma) > 1/32 on K_x when s is a saddle and C > 0.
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
'''
body = '''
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

'''
main = s[m0:]
def r(a, b):
    global main
    assert main.count(a) == 1, (main.count(a), a); main = main.replace(a, b)
r("""    for j, q in ((0, a.g), (1, a.t), (2, a.e)):
        if q: assert a.case[0] != 'N' and R[j][0] <= q[0] < q[1] <= R[j][1]; R[j] = q""", """    if a.g: assert R[0][0] <= a.g[0] < a.g[1] <= R[0][1]; R[0] = a.g""")
r("ap.add_argument('--t', type=float, nargs=2); ap.add_argument('--e', type=float, nargs=2); ", "")
r("& (a.case[0] != 'N')", "& (a.case[0] in 'RPQ')")
main = main.replace('LO run', 'CO run').replace('LO VERDICT', 'CO VERDICT')
open('verify_co.py', 'w').write(head + s[i0:i1] + s[j0:j1] + body + main)
