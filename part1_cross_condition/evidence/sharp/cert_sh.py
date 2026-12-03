"""mpmath.iv re-proof of verify_sh's labels.  G in P, L, H, Q, T: first (1-2 gamma) lam f + s E, each N D^-k term differentiated directly, then the
verifier's two forms.  UQ: jets of exp(p log D) with the powers apart, then, if that fails, the verifier's jets of (N/D)^p.  SR, SZ: verifier's formulas.  X: same charts and C-term bounds; the q1 term by
its own end-point rule.  Type errors are NOT caught by the caller (only ValueError / ZeroDivisionError are)."""
import sys, os
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H_, '..', 'margin'))
from cert_lo import iv, mpf, V, cl, sq, pw, affine
up_ = lambda v: v+(abs(v)*2.220446049250313e-16+5e-324); dn_ = lambda v: v-(abs(v)*2.220446049250313e-16+5e-324)
g_, t_, e_, l_ = (0, .47), (0, .5), (0, 3.163), (0, 1)
ROOTS = {'T1': [(0, .5), t_, (.08, 1), (0, .1), (0, 1)], 'T2': [(0, .5), t_, (0, .08), (0, .1), (0, 7)], 'SR': [g_, t_, e_, l_, (0, up_(1/24.))],
         'SZ': [g_, t_, e_, (0, 1), (0, up_(1/4.7))], 'UQ': [g_, t_, e_, l_, (0, 24)]}
for c in '12':
    ROOTS['P'+c] = [g_, t_, e_, (0, up_(.2)), (0, 4.7), (0, 1), (0, 1)]; ROOTS['Q'+c] = [g_, t_, e_, (0, 1), (0, up_(.2)), (0, 4.7), (0, 1)]
    ROOTS['L'+c] = [g_, t_, (0, 1), (dn_(.2), 1), (0, 1), (0, 1), (0, 1)]; ROOTS['H'+c] = [g_, t_, (dn_(.2), 1), (.1, 1), (0, 1), (0, 1), (0, 1)]
M = iv.mpf(0.23).b; U = iv.mpf(5)
I = lambda a: iv.mpf(a)
def pr(x, y):                                                # product with x >= 0: >= 0 if both lower ends are
    z = x*y; return I([max(z.a, 0), z.b]) if x.a >= 0 and y.a >= 0 else z
def dw(a, Z, p):                                             # lower bound of a Z^p, p < 0
    a = a.a
    if a == 0: return mpf(0)
    if a > 0: return (I(a)*pw(I(Z.b), p)).a if Z.b > 0 else mpf(0)
    return (I(a)*pw(I(Z.a), p)).a
def f1(A, Bc, q, k):                                         # lower bound of A q^(-1-k) + Bc q^-k
    if A.a >= 0 and Bc.a >= 0: return (I(dw(A, q, -1-k))+I(dw(Bc, q, -k))).a
    if not q.a > 0: raise ValueError
    if A.a < 0: return min((pw(I(z), -1-k)*(I(A.a)+I(Bc.a)*I(z))).a for z in (q.a, q.b))   # increasing, or increasing then decreasing
    return (I(dw(A, q, -1-k))+I(dw(Bc, q, -k))).a
def Gforms(g, tau, s, u, R, E, lam, eta, want):
    """True if G > 0 is proved (want = 2); otherwise bounds (F lower, F upper, powers)."""
    k = 1-g; P = cl(1-2*g, 0, 1); rho = sq(lam)*R; lR = lam*R; b0 = R*sq(s)+sq(u); es = E*s*u
    Q, A = b0+es, b0+2*es; Ma = s*(E-lR)+cl(1-eta, 0, 1)*u; m = u-lR*s; W = u+(E-lR)*s; c1, c2, c3 = 1+rho-2*eta, cl(1+rho-eta, 0, 9), 1+rho
    Ap, Bp, Qp = pw(A, -k), pw(b0, -k), pw(Q, -k)
    if want != 2: return affine(tau, (Ma*Ap+m*Bp).a, (W*Qp).a), -affine(tau, -(Ma*Ap+m*Bp).b, -(W*Qp).b)
    d = lambda D_, N, N1, D, D1: -(D_*(N1-k*N*D1/D))
    ea = d(Ap, Ma, c1, A, 2*Ma)+d(Bp, m, c3, b0, 2*m); eb = d(Qp, W, c2, Q, 2*W-E*s-eta*u); w = P*lam
    if affine(tau, (w*(Ma*Ap+m*Bp)+s*ea).a, (w*W*Qp+s*eb).a) > 0: return True
    aA, aB, aQ = Ap/A, Bp/b0, Qp/Q; D2 = sq(E)-R; N = sq(W)-R-c2*Q
    Ja, Jb = 2*(aA*D2-aB*R), aQ*N
    if affine(tau, Ja.a, Jb.a) > 0: return True
    if affine(tau, (P*(Ap*cl(1-eta, 0, 1)+Bp)+k*s*Ja).a, (P*Qp+k*s*Jb).a) > 0: return True
    return affine(tau, (Ap*(2*k*s*D2/A+P*cl(1-eta, 0, 1))-Bp*(2*k*s*R/b0-P)).a, (Qp*(k*s*(sq(W)-R)/Q-(g-k*lam*W))).a) > 0
import collections
STAT = collections.Counter()                                 # which UQ formula proved each piece (per process)
def jm(u, v): return (u[0]*v[0], u[0]*v[1]+u[1]*v[0], u[0]*v[2]+2*u[1]*v[1]+u[2]*v[0])
def jp(D, p):                                                # jet of exp(p log D)
    if not D[0].a > 0: raise ValueError
    h1 = D[1]/D[0]; h2 = D[2]/D[0]-sq(h1); y = iv.exp(p*iv.log(D[0])); return (y, y*p*h1, y*(sq(p*h1)+p*h2))
def prove(case, lo, hi, code):
    v = [V(a, b) for a, b in zip(lo, hi)]; g, tau = v[:2]; k = 1-g; P = cl(1-2*g, 0, 1)
    if case in ('T1', 'T2'):
        eta, om, z = v[2:]
        if case == 'T2': u = z; s = cl(1-eta*u, 0, 1)
        else: s = z; u = cl(1-s, 0, 1)/eta
        if code == 5: return (om*sq(s)+sq(u)).b < 0.0625
        return code == 2 and Gforms(g, tau, s, u, om, I(1), eta, eta, 2)
    if case in ('SR', 'UQ'):
        e, l, r = v[2:]; el = e*l
        if code == 5: return el.a > 1
        o = cl(1-el, 0, 1)
        if case == 'SR':
            a, b, q, w = sq(r)+2*e*r+1, sq(r)+1, sq(r)+e*r+1, r*(r+l)
            ga = pw(a, -k)*(2*k*(sq(e)-1)*w/a+P*o)-pw(b, -k)*(2*k*w/b-P); gb = pw(q, -k)*(k*(1+(e-l)*r)*(e*r+2)/q-1)
            return code == 2 and affine(tau, ga.a, gb.a) > 0
        zero = I(0); two = I(2); r2 = sq(r); a, b, q = (r2+2*e*r+1, 2*(r+e), two), (r2+1, 2*r, two), (r2+e*r+1, 2*r+e, two); w = (1+l*r, l, zero)
        na = tuple(2*k*(sq(e)-1)*x+P*o*y for x, y in zip(w, a)); nb = tuple(2*k*x-P*y for x, y in zip(w, b)); V1 = r+e-l
        nq = (k*V1*(e+2*r)-q[0], k*(e+2*r+2*V1)-q[1], 4*k-2); h = jp(q, 1+k)
        def jr(N, D):                                        # jet of (N/D)^(1+k), as in the verifier: keeps N and D together, so it is tighter
            R0 = N[0]/D[0]; L1 = N[1]/N[0]-D[1]/D[0]; L2 = N[2]/N[0]-sq(N[1]/N[0])-(D[2]/D[0]-sq(D[1]/D[0])); y = pw(R0, 1+k); m = (1+k)*L1; return y, y*m, y*(sq(m)+(1+k)*L2)
        if code not in (2, 3): return False
        for pa, pb in ((lambda: jm(h, jp(a, -1-k)), lambda: jm(h, jp(b, -1-k))), (lambda: jr(q, a), lambda: jr(q, b))):     # powers apart first, then the ratio
            J = [x-y for x, y in zip(jm(pa(), na), jm(pb(), nb))]
            low = [affine(tau, (-J[i]).a, (-nq[i]).a) for i in range(3)]; upp = [-affine(tau, J[i].a, nq[i].a) for i in range(3)]
            if (low[0] >= 0) if code == 2 else (low[1] > 0 or upp[1] < 0 or upp[2] < 0): STAT['apart' if 'jp' in pa.__code__.co_names else 'ratio'] += 1; return True
        return False
    if case == 'SZ':
        e, d, w = v[2:]; l = d*w; s = cl(1-d, 0, 1); sv = s*w; b = sq(sv)+1; q = b+e*sv; a = q+e*sv; W = 1+(e-l)*sv; v2 = sq(w)
        if code == 5: return (e*l).a > 1
        ga = pw(a, -k)*(2*k*s*v2*(sq(e)-1)/a+P*cl(1-e*l, 0, 1))-pw(b, -k)*(2*k*s*v2/b-P); gb = pw(q, -k)*(k*s*(sq(W)-v2)/q-(g-k*d*W))
        return code == 2 and affine(tau, ga.a, gb.a) > 0
    if case[0] == 'Q':
        e, a, r, z, c = v[2:]; lam = a*r; eta = e*lam; R, E = I(1), e; u = z; s = cl(1-lam*z, 0, 1)
        if code == 5: return eta.a > 1 or lam.a > 1 or (lam*z).a > 1
        eta = cl(eta, 0, 1)
    elif case[0] == 'P': E, lam, u, p, c = v[2:]; R = I(1); eta = cl(E*lam, 0, 1); s = cl(1-lam*u, 0, 1)
    elif case[0] == 'L': E, lam, s, w, c = v[2:]; R = I(1); eta = cl(E*lam, 0, 1); d = cl(1-s, 0, 1); u = d/lam
    else: lam, R, s, w, c = v[2:]; E = I(1); eta = lam; d = cl(1-s, 0, 1); u = d/lam
    if code == 5: return False
    if code == 2: return Gforms(g, tau, s, u, R, E, lam, eta, 2)
    rho = sq(lam)*R; om1 = cl(1-eta, 0, 1); c1, c2, c3 = 1+rho-2*eta, cl(1+rho-eta, 0, 9), 1+rho; E2 = sq(E)
    if code == 6: t = R-tau*E2; return t.a >= 0 and (k*sq(lam)*t+g*c2).a > M
    if code == 1: return Gforms(g, tau, s, u, R, E, lam, eta, 1)[1] <= 0
    if code != 4: return False
    if case[0] == 'Q':
        x = cl(1-a, 0, 1); dc = z*c; o = cl(1-lam*dc, 0, 1); q3 = r*x*o+dc; t1, t2 = e*o, e*r*dc*x
        if case == 'Q2': t1, t2 = t2, t1
        q2 = q3+t1; q1 = q2+t2; e1 = 1-E2; on = I(1); Hb = min((I(a.b)*I(lam.b)).b, mpf(1)); Ha = (I(a.a)*I(lam.a)).a
        try:
            T1 = affine(tau, (I(dw(k*e1, q1, -1-k))+I(dw(k, q3, -1-k))).a, dw(k, q2, -1-k)); T2 = affine(tau, (I(dw(c1, q1, -k))+I(dw(c3, q3, -k))).a, dw(c2, q2, -k))
            if T1 > 0 and T2 > 0 and (iv.exp(g*iv.log(I(T2))+k*iv.log(I(T1)/sq(I(a.b)))-k*iv.log(k))).a > M: return True
            if T1 >= 0 and T2 >= 0 and Ha > 0 and Hb > 0 and (I((pw(I(min(Ha, 1)), I(g.b))*I(T1)/sq(I(a.b))).a)+I((I(g.a)*I(pw(I(Hb), -k).a)*I(T2)).a)).a > M: return True
        except ValueError: pass
        rk = pr(r, k); Y = affine(tau, (I(f1(pr(r, k*e1), pr(g, c1), q1, k))+I(dw(rk, q3, -1-k))+I(dw(pr(g, c3), q3, -k))).a, (I(dw(rk, q2, -1-k))+I(dw(pr(g, c2), q2, -k))).a)
        return Y > 0 and Hb > 0 and (I(Y)*I(pw(I(Hb), -k).a)).a > M
    if case[0] == 'P': al = u+cl(U-u, 0, 9)*p; be = u*c; xl, xo = cl(1-lam*al, 0, 1), cl(1-lam*be, 0, 1)
    else: xl = s*w; al = cl(d+s*cl(1-w, 0, 1), 0, 1)/lam; bh = d*cl(1-c, 0, 1); be = bh/lam; xo = cl(1-bh, 0, 1)
    if case[1] == '2': al, be = be, al; x, y = xo, xl
    else: x, y = xl, xo
    ab = al*be; q3 = R*x*y+ab; q2 = q3+E*al*y; q1 = q2+E*x*be; alt = R*x*y+E*(al+be)+ab*(1-2*eta); q1 = I([max(q1.a, alt.a, 0), min(q1.b, alt.b)])
    kR = pr(k, R); Y = affine(tau, (I(f1(pr(k, R-E2), pr(g, c1), q1, k))+I(dw(kR, q3, -1-k))+I(dw(pr(g, c3), q3, -k))).a, (I(dw(kR, q2, -1-k))+I(dw(pr(g, c2), q2, -k))).a)
    ct = mpf(0)
    if g.a > 0 and lam.a > 0:
        try:
            F = Gforms(g, tau, s, u, R, E, lam, eta, 1)[0]
            if F > 0 and s.b > 0:
                cf = []
                if case[0] == 'P':
                    if s.a > 0 and (xl*xo).b > 0: cf.append((I(pw(I(s.a), P).a)*I(pw(I((xl*xo).b), -k).a)).a)
                    if xo.b > 0: cf.append((iv.exp(-g*iv.log(I(s.b))-k*iv.log(I(xo.b)))).a)
                elif w.b > 0 and xo.b > 0: cf.append((iv.exp(-g*iv.log(I(s.b))-k*iv.log(I(w.b)*I(xo.b)))).a)
                if cf: ct = (I(g.a)*I(lam.a)*I(F)*I(max(cf))).a
        except (ValueError, ZeroDivisionError): ct = mpf(0)
    need = (I(M)*pw(I(lam.b), 2*I(k.a))).b if lam.b > 0 else mpf(0)
    return (I(Y)+I(ct)).a > need
