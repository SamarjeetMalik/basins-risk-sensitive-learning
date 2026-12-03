"""MARGIN (kappa/4) version of mid_gamma/check_mid_cert.py: only prove() and ROOTS are used (by check_margin_cert.py).
For every saved run: (1) the boxes tile the run's starting box exactly; (2) K random boxes are re-proved with mpmath.iv (64 bits), up to 14
further cuts.  F and G are written as N D^-k terms with derivative D^-k (N' - k N D'/D) (not the factored form of verify_mid), G = -eta (2g-1) F - s dF/du.
The (x, y) charts, the C-term bounds, the affine-in-tau step and K's scaled form are the same as in the verifier.
Run: python -I check_mid_cert.py RUNSDIR K NPROC   (fails unless exactly the 25 expected runs are present)"""
import sys, os, re, glob, json, time
import numpy as np
from multiprocessing import Pool
from mpmath import iv, mpf
iv.prec = 64
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
from cert_lo import tile, V, cl, sq, pw, affine
ROOTS = {'K': [(.5, .95), (0, 1), (0, .45), (0, 1)], 'B1': [(.5, .95), (0, .5), (.1, 1), (0, .5), (0, 1), (0, 1), (0, 1)], 'C1': [(.5, .95), (0, .5), (0, .1), (0, .5), (0, 1.), (0, 1), (0, 1)]}
ROOTS['B2'] = ROOTS['B1']; ROOTS['C2'] = ROOTS['C1']
pz = lambda Y, p: iv.mpf([(pw(iv.mpf(Y.a), p).a if Y.a > 0 else 0), (pw(iv.mpf(Y.b), p).b if Y.b > 0 else 0)])
def prove(case, l, h, code):
    v = [V(a, b) for a, b in zip(l, h)]
    if case == 'K':
        g, eta, b, hh = v; k = 1-g; k4 = (k/4).b; u = b*hh; s = cl(1-eta*u, mpf('0.5'), 1); w = cl(1-sq(hh), 0, 1); om = sq(b)*w/sq(s)
        if code == 5: return om.a > k4 or u.a > k4
        om = cl(om, 0, k4); u = cl(u, 0, k4); rho = sq(eta)*om; e = eta*om; A = b*(b+2*s*hh); Q = b*(b+s*hh)
        M = s-e*s+(1-eta)*u; W = s-e*s+u; Qu = 2*W-s-eta*u; r = hh-eta*b*w/s; he = eta*cl(2*g-1, 0, 1)
        R = pz(cl(b+2*s*hh, 0, 9), 2*k)*pz(cl(A, 0, 9), g)
        TA = s*(2*k*sq(M)-(1+rho-2*eta)*A-R*(1+rho-2*k*sq(r)))-he*(M*A+b*r*R); TQ = s*(k*W*Qu-(1+rho-eta)*Q)-he*W*Q
        return TA.a > 0 and TQ.a > 0
    g, tau, eta, om, z = v[:5]; k = 1-g
    if case[0] == 'C': u = z; s = cl(1-eta*u, 0, 1); dl = cl(eta*u, 0, 1)
    else: s = z; dl = cl(1-s, 0, 1); u = dl/eta
    if code == 5: k4 = (k/4).a; return om.a > tau.b or (om.b <= k4 and u.b <= k4)
    rho = sq(eta)*om; e = eta*om; c1, c2, c3 = 1+rho-2*eta, cl(1+rho-eta, 0, 9), 1+rho; he = eta*cl(2*g-1, 0, 1)
    # on valid points om > k/4 or u > k/4, and om <= tau
    b0 = om*sq(s)+sq(u); b1 = 2*(u-e*s); T = []
    for N, N1, Dd, D1 in ((s-e*s+(1-eta)*u, 1-2*eta+rho, b0+2*u*s, 2*(s-e*s+(1-eta)*u)), (u-e*s, 1+rho, b0, b1), (s-e*s+u, 1-eta+rho, b0+u*s, s-2*e*s+(2-eta)*u)):
        if not Dd.a > 0: T.append(None); continue               # power not defined on the box (om = u = 0 touched): only X or code 6 can apply
        P = pw(Dd, -k); T.append((P*N, -(P*(N1-k*N*D1/Dd)), P, N, Dd))
    Fl = None
    if all(T):
        Fl = affine(tau, (T[0][0]+T[1][0]).a, T[2][0].a)
        if code == 1: return -affine(tau, -(T[0][0]+T[1][0]).b, -T[2][0].b) <= 0
        if code == 2:
            x = cl(sq(u-e*s)/b0, 0, 10); eB = -(T[1][2]*(c3-2*k*x))                  # sharper form of the B term of E
            for Eb_ in (T[1][1], eB):
                Ga = s*(T[0][1]+Eb_)-he*(T[0][0]+T[1][0]); Gb = s*T[2][1]-he*T[2][0]
                if affine(tau, Ga.a, Gb.a) > 0: return True
            return False
    elif code in (1, 2): return False
    p, q = v[5], v[6]; F0 = iv.mpf(max(Fl, 0)) if Fl is not None else iv.mpf(0); c = iv.mpf(0); pos_ = Fl is not None and Fl > 0
    if case[0] == 'B':
        sm = s*p; asm = dl+s*cl(1-p, 0, 1); bg = q; ab_ = cl(1-q, 0, 1); W = iv.mpf(p.b)*iv.mpf(bg.b)
        if pos_ and s.b > 0 and W.b > 0: c = eta*g*F0*iv.mpf(iv.exp(-g*iv.log(iv.mpf(s.b))-k*iv.log(iv.mpf(W.b))).a)
        X = (sm, bg, asm/eta, ab_/eta) if case[1] == '1' else (bg, sm, ab_/eta, asm/eta)
    else:
        be = u+cl(1-u, 0, 1)*p; al = q
        if case == 'C2': al, be = be, al
        X = (cl(1-eta*al, 0, 1), cl(1-eta*be, 0, 1), al, be)
        if pos_: c = eta*g*F0
    x, y, al, be = X; Z3 = om*x*y+al*be; Z2 = Z3+al*y; Z1 = Z2+x*be; Zb = om*x*y+al+be+(1-2*eta)*al*be; Z1 = iv.mpf([max(Z1.a, Zb.a), min(Z1.b, Zb.b)])
    if code == 6: return ((g*c2-iv.mpf((k/4).b))*Z1-k*cl(tau-om, 0, 1)).a > 0
    dec = lambda Z, a, b: (iv.mpf(max(a.a, 0))*iv.exp((g-2)*iv.log(iv.mpf(Z.b)))+iv.mpf(max(b.a, 0))*iv.exp((g-1)*iv.log(iv.mpf(Z.b)))).a if Z.b > 0 else 0
    if not Z1.a > 0: raise ValueError
    f1 = None; kw = k*cl(1-om, 0, 1)                          # f1 increases, or increases then decreases: minimum at an endpoint
    for zz in (Z1.a, Z1.b):
        Zi = iv.mpf(zz); t = (pw(Zi, -1-k)*(g*c1*Zi-kw)).a; f1 = t if f1 is None else min(f1, t)
    return (iv.mpf(affine(tau, (iv.mpf(f1)+iv.mpf(dec(Z3, k*om, g*c3))).a, dec(Z2, k*om, g*c2)))+iv.mpf(c.a)-iv.mpf((k/4).b)).a > 0
