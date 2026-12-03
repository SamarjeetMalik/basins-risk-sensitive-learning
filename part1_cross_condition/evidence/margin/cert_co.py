"""mpmath.iv re-proof of verify_co's labels.  G in S1, R, P, Q is (1-2 gamma) l f + s E, with each N D^-k term differentiated directly; T1, T2 the
same in eta units (other forms than the verifier's; its own form is tried if that one fails).  In S2 the verifier's formulas are used.
X comes from Q1, Q2, Q3 in the same charts, with the monotone bound for each single power."""
from cert_lo import iv, mpf, V, cl, sq, pw, affine
EM, LM, GAP, D_, U_, M_ = 3.163, 0.74, 0.0345, 1.3, 4.0, 0.03125
g_, t_, e_, l_ = (0, .09375), (0, .5), (0, EM), (0, LM)
ROOTS = {'T1': [g_, t_, (0.08, 1), (0, 0.1), (0, 1)], 'T2': [g_, t_, (0, 0.08), (0, 0.1), (0, 7)], 'S1': [g_, t_, e_, l_, (1.3, 2)], 'S2': [g_, t_, e_, (0, 1), (0, .5)]}
for c in ('R', 'P1', 'P2'): ROOTS[c] = [g_, t_, e_, l_, (0, 1.3), (0, 1), (0, 1)]
for c in ('Q1', 'Q2'): ROOTS[c] = [g_, t_, e_, (0, 1), (0, .25), (0, 1.3), (0, 1)]
def down(a, Z, p):                                           # lower bound of a Z^p (p < 0), a an interval
    a = a.a
    if a >= 0: return (iv.mpf(a)*pw(iv.mpf(Z.b), p)).a if Z.b > 0 else mpf(0)
    return (iv.mpf(a)*pw(iv.mpf(Z.a), p)).a                  # raises if Z.a = 0
def prove(case, l0, h0, code):
    v = [V(a, b) for a, b in zip(l0, h0)]; g, tau = v[:2]; k = 1-g; P = 1-2*g
    if case in ('T1', 'T2'):
        eta, om, z = v[2:]
        if case == 'T2': u = z; dl = cl(eta*u, 0, 1); s = cl(1-eta*u, 0, 1)
        else: s = z; dl = cl(1-s, 0, 1); u = dl/eta
        b0 = om*sq(s)+sq(u)
        if code == 5: return b0.b < 0.0625
        rho = sq(eta)*om; e = eta*om; c3 = 1+rho; T = []
        for N, N1, Dd, D1 in ((s-e*s+(1-eta)*u, 1-2*eta+rho, b0+2*u*s, 2*(s-e*s+(1-eta)*u)), (u-e*s, 1+rho, b0, 2*(u-e*s)), (s-e*s+u, 1-eta+rho, b0+u*s, s-2*e*s+(2-eta)*u)):
            R = pw(Dd, -k); T.append((R*N, -(R*(N1-k*N*D1/Dd))))
        w = eta*P
        if affine(tau, (w*(T[0][0]+T[1][0])+s*(T[0][1]+T[1][1])).a, (w*T[2][0]+s*T[2][1]).a) > 0: return True
        W = s-e*s+u; A = b0+2*s*u; Q = b0+s*u
        ga = pw(A, -k)*(2*k*s*(1-om)/A+P*(1-eta))-pw(b0, -k)*(2*k*s*om/b0-P); gb = pw(Q, -k)*(k*s*(sq(W)-om)/Q-(g-k*eta*W))
        return affine(tau, ga.a, gb.a) > 0
    e = v[2]; te = tau*sq(e)
    if case == 'S2':
        d, vv = v[3:]; l = d*vv; s = cl(1-d, 0, 1)
    elif case[0] == 'Q': a, r, z, c = v[3:]; l = a*r; s = None
    else: l, z = v[3:5]; s = None
    if code == 5:
        if te.a > 1 or (e*l).a > 1 or l.a > LM or (sq(l)*(1-te)).a > GAP: return True
        if case != 'S2' and (l*z).a > 1: return True
        return case[0] == 'P' and (l*(z+cl(U_-z, 0, 9)*v[5])).a > 1
    el = e*l; om1 = cl(1-el, 0, 1)
    if code == 2:
        if case == 'S2':
            sv = s*vv; B = sq(sv)+1; Q = B+e*sv; A = Q+e*sv; W = 1+(e-l)*sv; v2 = sq(vv)
            ga = pw(A, -k)*(2*k*s*v2*(sq(e)-1)/A+P*om1)-pw(B, -k)*(2*k*s*v2/B-P); gb = pw(Q, -k)*(k*s*(sq(W)-v2)/Q-(g-k*d*W))
            return affine(tau, ga.a, gb.a) > 0
        dl = cl(l*z, 0, 1); s = cl(1-l*z, 0, 1); rho = sq(l); B = sq(s)+sq(z); ez = e*s*z; T = []
        for N, N1, Dd, D1 in (((e-l)*s+(1-el)*z, 1+rho-2*el, B+2*ez, 2*((e-l)*s+(1-el)*z)), (z-l*s, 1+rho, B, 2*(z-l*s)), (z+(e-l)*s, 1+rho-el, B+ez, 2*(z+(e-l)*s)-e*s-el*z)):
            R = pw(Dd, -k); T.append((R*N, -(R*(N1-k*N*D1/Dd))))
        w = P*l
        if affine(tau, (w*(T[0][0]+T[1][0])+s*(T[0][1]+T[1][1])).a, (w*T[2][0]+s*T[2][1]).a) > 0: return True
        A, Q, W = B+2*ez, B+ez, z+(e-l)*s
        ga = pw(A, -k)*(2*k*s*(sq(e)-1)/A+P*om1)-pw(B, -k)*(2*k*s/B-P); gb = pw(Q, -k)*(k*s*(sq(W)-1)/Q-(g-k*l*W))
        return affine(tau, ga.a, gb.a) > 0
    if code != 4: return False
    rho = sq(l); c1, c2, c3 = 1+rho-2*el, cl(1+rho-el, 0, 9), 1+rho; e1 = 1-sq(e)
    if case[0] == 'Q':
        x = cl(1-a, 0, 1); dc = z*c; o = cl(1-l*dc, 0, 1); q3 = r*x*o+dc; t1, t2 = e*o, e*r*dc*x
        if case == 'Q2': t1, t2 = t2, t1
        q2 = q3+t1; q1 = q2+t2; one = iv.mpf(1)
        T1 = affine(tau, (iv.mpf(down(k*e1, q1, -1-k))+iv.mpf(down(k*one, q3, -1-k))).a, down(k*one, q2, -1-k))
        T2 = affine(tau, (iv.mpf(down(c1, q1, -k))+iv.mpf(down(c3, q3, -k))).a, down(c2, q2, -k))
        if T1 > 0 and T2 > 0:
            gb_ = iv.mpf(g.b); two = gb_*iv.exp(min((iv.mpf(1-gb_.b)/gb_).a, mpf(900))*iv.log(iv.mpf(2)))     # gamma 2^(k/gamma) at sup gamma
            if (iv.mpf(T1)/(2*sq(iv.mpf(a.b)))).a > M_ and (two*iv.mpf(T2)).a > M_: return True
        if T1 >= 0 and T2 >= 0:
            Hl = (iv.mpf(a.a)*iv.mpf(l.a)).a; Hh = (iv.mpf(a.b)*iv.mpf(l.b)).b; s1 = iv.mpf(0)
            if Hl > 0: s1 = iv.mpf((pw(iv.mpf(min(Hl, 1)), iv.mpf(g.b))*iv.mpf(T1)/sq(iv.mpf(a.b))).a)
            s2 = (iv.mpf(g.a)*iv.mpf(pw(iv.mpf(min(Hh, 1)), -k).a)*iv.mpf(T2)).a if Hh > 0 else 0
            return (s1+iv.mpf(s2)).a > M_
        return False
    p, q = v[5:7]
    if case == 'R': al = z+cl(D_-z, 0, 9)*p; be = z+cl(D_-z, 0, 9)*q
    else:
        al = z+cl(U_-z, 0, 9)*p; be = z*q
        if case == 'P2': al, be = be, al
    x, y = cl(1-l*al, 0, 1), cl(1-l*be, 0, 1); ab = al*be; q3 = x*y+ab; q2 = q3+e*al*y; q1 = q2+e*x*be; alt = x*y+e*(al+be)+ab*(1-2*el); q1 = iv.mpf([max(q1.a, alt.a), min(q1.b, alt.b)])
    # f1(q) = k e1 q^(-1-k) + g c1 q^-k.  If k e1, g c1 >= 0, f1 decreases (minimum at sup q1); if k e1 < 0, f1 increases or
    # increases then decreases (minimum at an end).  If k e1 >= 0 and g c1 < 0 the two terms are bounded separately.
    A_, B_ = (k*e1).a, (g*c1).a
    if A_ >= 0 and B_ >= 0: f1 = (iv.mpf(down(iv.mpf(A_), q1, -1-k))+iv.mpf(down(iv.mpf(B_), q1, -k))).a   # both decrease: at sup q1 (q1 may touch 0)
    elif not q1.a > 0: raise ValueError
    elif A_ < 0:
        f1 = None
        for zz in (q1.a, q1.b):
            Zi = iv.mpf(zz); t = (pw(Zi, -1-k)*(iv.mpf(A_)+iv.mpf(B_)*Zi)).a; f1 = t if f1 is None else min(f1, t)
    else: f1 = (iv.mpf(down(iv.mpf(A_), q1, -1-k))+iv.mpf(down(iv.mpf(B_), q1, -k))).a
    f2 = (iv.mpf(down(k, q2, -1-k))+iv.mpf(down(g*c2, q2, -k))).a; f3 = (iv.mpf(down(k, q3, -1-k))+iv.mpf(down(g*c3, q3, -k))).a
    need = (iv.mpf(M_)*pw(iv.mpf(l.b), 2*iv.mpf(k.a))).b if l.b > 0 else mpf(0)
    return affine(tau, (iv.mpf(f1)+iv.mpf(f3)).a, f2) > need
