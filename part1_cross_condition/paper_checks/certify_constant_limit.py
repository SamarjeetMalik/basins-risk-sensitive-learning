"""Interval proof (mpmath.iv, 60 digits): no constant of 0.2335002 or more can replace 0.23 in Theorem 6.1 or Theorem S1 for every gamma < 1/2.

Parameters (exact decimals): gamma = 10^-6, tau = 1/2, eta = 1, rho = 0.3038, s0 = 0.84644, C = R_tau(s0).
It proves:
  (1) F(s0) > 0 and G(s0) < 0, so C > 0 and R_tau'(s0) < 0, that is, D'(s0) > 0;
  (2) X/gamma < 0.2335002 at (s0, 1);
  (3) D has exactly three zeros in (0,1), all simple: a sink, the saddle s0 and another sink.  So N = 3, eps_2 = -, eps_3 = + and
      sigma_- = sigma_+ = s0.  The hypotheses of Theorem 6.1 hold, and (s0, 1) is in the cross.
How (3) works, with R = s^(1-2 gamma) rho^(-gamma) F and R' = s^(-2 gamma) rho^(-gamma) G (supplement, eq. (S1)); D has the sign of C - R:
  (0, 0.05]       R < C.  (F <= sup F, s^(1-2 gamma) <= 0.05^(1-2 gamma) and C > 0.)
  [0.05, 0.40]    R < C, on small intervals
  [0.40, 0.45]    G > 0, so R increases, with R(0.40) < C < R(0.45): exactly one zero.  R' > 0 there, so it is a simple sink.
  [0.45, 0.84]    R > C, on small intervals
  [0.84, 0.86]    G' > 0, so R' changes sign at most once, from - to +.  R(0.84) > C and R(0.86) > C.  So R = C at most twice there.
                  R(s0) = C and R'(s0) < 0, so R < C just above s0.  So there is exactly one more zero, above s0.
                  R' > 0 there, because R' <= 0 would make R decrease from s0 to that point.  So it is a simple sink.
  [0.86, 1]       R > C, on small intervals
Uses formulas from the paper, typed here separately.  Its results do not check those formulas: some typing errors (for example in F'' or c_1)
would still give "all proved".  Assumes that mpmath.iv is correct.  Nothing here is formally verified.
Run: python -I -B certify_constant_limit.py"""
import sys
from mpmath import iv, mp, mpf
iv.dps = 60; mp.dps = 60
I = iv.mpf
g, t, e, r, s0 = I('1e-6'), I('0.5'), I(1), I('0.3038'), I('0.84644'); k = 1 - g
w = (t, 1 - 2*t, t); c = (1 + r - 2*e, 1 + r - e, 1 + r); rho_k = (r - e*e, r, r)
pw = lambda b, p: iv.exp(p*iv.log(b))
def sq(x):                                            # exact-range square, so P_3 = rho s^2 + (1-s)^2 stays positive
    a, b = abs(x.a), abs(x.b); hi = max(a, b); lo = mpf(0) if x.a <= 0 <= x.b else min(a, b)
    return I([lo, hi])*I([lo, hi])
def diag(s):
    """P_k, P_k', P_k'' and n_k, n_k' on the diagonal (n_k'' = 0)."""
    d = 1 - s; p3 = r*sq(s) + sq(d); m = s*d; q = 2*r*s - 2*d; mp_ = d - s
    P = (p3 + 2*e*m, p3 + e*m, p3); dP = (q + 2*e*mp_, q + e*mp_, q); ddP = (2*r + 2 - 4*e, 2*r + 2 - 2*e, 2*r + 2)
    n = ((e - r)*s + (1 - e)*d, (e - r)*s + d, d - r*s); dn = (2*e - 1 - r, e - r - 1, -1 - r)
    return P, dP, ddP, n, dn
def F(s): P, _, _, n, _ = diag(s); return sum(a*x*pw(p, -k) for a, x, p in zip(w, n, P))
def dF(s):
    P, dP, _, n, dn = diag(s); return sum(a*pw(p, -k)*(y - k*x*q/p) for a, x, y, p, q in zip(w, n, dn, P, dP))
def ddF(s):
    P, dP, ddP, n, dn = diag(s)
    return sum(a*pw(p, -k)*(-2*k*y*q/p - k*x*qq/p + k*(k + 1)*x*sq(q)/sq(p)) for a, x, y, p, q, qq in zip(w, n, dn, P, dP, ddP))
G = lambda s: (1 - 2*g)*F(s) + s*dF(s)
dG = lambda s: (2 - 2*g)*dF(s) + s*ddF(s)
R = lambda s: pw(s, 1 - 2*g)*pw(r, -g)*F(s)
def X(s, x, y):                                       # X/gamma, eq. (S2), with C = R_tau(s)
    q3 = r*x*y + (1 - x)*(1 - y); q2 = q3 + e*(1 - x)*y; Q = (q2 + e*x*(1 - y), q2, q3)
    return g*pw(s, 1 - 2*g)*F(s)*pw(x*y, -k) + sum(a*pw(q, -1 - k)*(k*h + g*cc*q) for a, q, h, cc in zip(w, Q, rho_k, c))
def cover(f, a, b, depth=40):
    """Proves f > 0 on [a, b] by cutting the interval; returns the number of pieces, or None if it can't."""
    st = [(I(a), I(b), 0)]; n = 0
    while st:
        lo, hi, d = st.pop(); z = I([lo.a, hi.b]); v = f(z)
        if v.a > 0: n += 1; continue
        if d >= depth: return None
        mid = I((z.a + z.b)/2); st += [(I(lo.a), I(mid.b), d + 1), (I(mid.a), I(hi.b), d + 1)]
    return n
ok = []
def say(name, v, extra=''):
    ok.append(bool(v)); print(('PROVED  ' if v else 'FAILED  ') + name, extra)
C = R(s0); x = X(s0, s0, I(1)); show = lambda v: '[%s, %s]' % (mp.nstr(mpf(v.a), 12), mp.nstr(mpf(v.b), 12))
say('F(s0) > 0', F(s0).a > 0, show(F(s0))); say('G(s0) < 0', G(s0).b < 0, show(G(s0))); say('C > 0', C.a > 0, show(C)); say('X/gamma < 0.2335002 at (s0, 1)', x.b < I('0.2335002').a, show(x))
z = I([0, I('0.05').b]); top = F(z)
say('R < C on (0, 0.05]', top.a > 0 and (pw(I('0.05'), 1 - 2*g)*pw(r, -g)*I(top.b)).b < C.a)
say('R < C on [0.05, 0.40]', cover(lambda s: C - R(s), '0.05', '0.40'))
say('R increases on [0.40, 0.45], from below C to above C', cover(G, '0.40', '0.45') and R(I('0.40')).b < C.a and R(I('0.45')).a > C.b)
say('R > C on [0.45, 0.84]', cover(lambda s: R(s) - C, '0.45', '0.84'))
say("G' > 0 on [0.84, 0.86]; R(0.84) > C; R(0.86) > C; 0.84 < s0 < 0.86", cover(dG, '0.84', '0.86') and R(I('0.84')).a > C.b and R(I('0.86')).a > C.b and I('0.84').b < s0.a and s0.b < I('0.86').a)
say('R > C on [0.86, 1]', cover(lambda s: R(s) - C, '0.86', '1'))
print('all proved:', all(ok), '(%d checks)' % len(ok)); sys.exit(0 if all(ok) else 1)
