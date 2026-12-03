"""MARGIN (1/32) version of low_gamma/check_low_cert.py: prove(), ROOTS and helpers (used by check_margin_cert.py).
For every saved run: (1) the saved boxes tile the run's root box exactly (rebuild the bisection tree);
(2) K random boxes are re-proved with mpmath.iv (64 bits), up to 14 further cuts, from formulas written separately:
each F or -dF/du term is N D^-k with derivative D^-k (N' - k N D'/D), and X^ is summed from Z1, Z2, Z3 directly.
Run: python -I check_low_cert.py RUNSDIR K NPROC"""
import sys, os, re, glob, json, time
import numpy as np
from multiprocessing import Pool
from mpmath import iv, mpf
iv.prec = 64
def tile(lo, hi, L, H):
    D = len(L); st = [(L, H, np.arange(len(lo)))]; nl = 0
    while st:
        L, H, I = st.pop()
        if len(I) == 1:
            if not (np.array_equal(lo[I[0]], L) and np.array_equal(hi[I[0]], H)): return None
            nl += 1; continue
        if len(I) == 0: return None
        for d in range(D):
            m = 0.5*(L[d]+H[d]); a = hi[I, d] <= m; b = lo[I, d] >= m
            if np.all(a ^ b) and a.any() and b.any():
                H1 = H.copy(); H1[d] = m; L2 = L.copy(); L2[d] = m; st += [(L, H1, I[a]), (L2, H, I[b])]; break
        else: return None
    return nl
V = lambda a, b: iv.mpf([mpf(float(a)), mpf(float(b))])
cl = lambda x, a, b: iv.mpf([min(max(x.a, a), b), max(min(x.b, b), a)])
def sq(x): m = max(abs(x.a), abs(x.b)); n = 0 if x.a <= 0 <= x.b else min(abs(x.a), abs(x.b)); return iv.mpf([(iv.mpf(n)**2).a, (iv.mpf(m)**2).b])
def pw(Y, e):
    if not Y.a > 0: raise ValueError
    return iv.exp(e*iv.log(Y))
def affine(tau, a, b):                                       # lower bound of tau a + (1-2tau) b, a and b lower bounds
    out = None
    for t in (tau.a, tau.b):
        T = iv.mpf(t); th = cl(1-2*T, 0, 1); v = ((T*iv.mpf(a) if t > 0 else iv.mpf(0))+(th*iv.mpf(b) if th.b > 0 else iv.mpf(0))).a; out = v if out is None else min(out, v)
    return out
def prove(case, l, h, code):
    v = [V(a, b) for a, b in zip(l, h)]; one = iv.mpf(1)
    if case == 'N1':
        g, eta, b, hh = v; k = 1-g; u = b*hh; s = cl(1-eta*u, mpf('0.5'), 1); w = cl(1-sq(hh), 0, 1); om = sq(b)*w/sq(s)
        if code == 5: return om.a > 0.1
        om = cl(om, 0, mpf(0.1)); rho = sq(eta)*om; e = eta*om
        A = b*(b+2*s*hh); Q = b*(b+s*hh); M = s-e*s+(1-eta)*u; W = s-e*s+u; Qu = 2*W-s-eta*u
        pz = lambda Y, p: iv.mpf([(pw(iv.mpf(Y.a), p).a if Y.a > 0 else 0), (pw(iv.mpf(Y.b), p).b if Y.b > 0 else 0)])
        br = 1+rho-2*k*sq(hh-eta*b*w/s)
        TA = 2*k*sq(M)-(1+rho-2*eta)*A-pz(cl(b+2*s*hh, 0, 9), 2*k)*pz(cl(A, 0, 9), g)*br
        TQ = k*W*Qu-(1+rho-eta)*Q
        return TA.a > 0 and TQ.a > 0
    if case == 'N5':
        g, tau, om, d, vv = v
        if code == 5: return om.a > tau.b or (d*vv).a > 0.08
        eta = cl(d*vv, 0, mpf(0.08)); k = 1-g; sv = cl(1-d, 0, 1)*vv; e = eta*om; rho = sq(eta)*om
        A = om*sq(sv)+2*sv+1; Bq = om*sq(sv)+1; Q = om*sq(sv)+sv+1; M = sv-e*sv+1-eta; m3 = 1-e*sv; W = sv-e*sv+1; Qu = 2*W-sv-eta
        Ea = pw(A, -k)*(2*k*sq(M)/A-(1+rho-2*eta))-pw(Bq, -k)*(1+rho-2*k*sq(m3)/Bq); Eb = pw(Q, -k)*(k*W*Qu/Q-(1+rho-eta))
        return affine(tau, Ea.a, Eb.a) > 0
    g, tau, eta, om, z = v[:5]; k = 1-g
    if case in ('N3', 'N4', 'C1', 'C2'): u = z; s = cl(1-eta*u, 0, 1); dl = cl(eta*u, 0, 1)
    else: s = z; dl = cl(1-s, 0, 1); u = dl/eta
    if code == 5: return om.a > tau.b or (case in ('N2', 'N3') and (om*sq(s)+sq(u)).b < 0.0625)
    rho = sq(eta)*om; e = eta*om; b0 = om*sq(s)+sq(u); b1 = 2*(u-e*s)
    T = []
    for N, N1, Dd, D1 in ((s-e*s+(1-eta)*u, 1-2*eta+rho, b0+2*u*s, 2*(s-e*s+(1-eta)*u)), (u-e*s, 1+rho, b0, b1), (s-e*s+u, 1-eta+rho, b0+u*s, s-2*e*s+(2-eta)*u)):
        P = pw(Dd, -k); T.append((P*N, -(P*(N1-k*N*D1/Dd))))
    Fa, Fb = T[0][0]+T[1][0], T[2][0]; Ea, Eb = T[0][1]+T[1][1], T[2][1]
    # sharper form of the B term of E: -P (c3 - 2k x), x = m3^2/B in [0, 1]
    P = pw(b0, -k); x = cl(sq(u-e*s)/b0, 0, 10); eB = -(P*(1+rho-2*k*x)); Ea2 = T[0][1]+eB; Ea = iv.mpf([max(Ea.a, Ea2.a), min(Ea.b, Ea2.b)])
    Fl = affine(tau, Fa.a, Fb.a)
    if code == 1: return -affine(tau, -Fa.b, -Fb.b) <= 0
    El = affine(tau, Ea.a, Eb.a)
    if code == 2:
        if El > 0: return True
        ga = eta*cl(1-2*g, 0, 1)
        return affine(tau, (ga*Fa+s*Ea).a, (ga*Fb+s*Eb).a) > 0 or (ga*iv.mpf(max(Fl, 0))+s*iv.mpf(El)).a > 0
    p, q = v[5], v[6]; F0 = iv.mpf(max(Fl, 0)); c = iv.mpf(0)
    if case[0] in 'AB' and case != 'A3':
        sm = s*p; asm = dl+s*cl(1-p, 0, 1)
        if case[0] == 'A': ab_ = dl*cl(1-q, 0, 1); bg = cl(1-ab_, 0, 1)
        else: bg = q; ab_ = cl(1-q, 0, 1)
        W = iv.mpf(p.b)*iv.mpf(bg.b)
        if Fl > 0 and s.b > 0 and W.b > 0: c = eta*g*F0*iv.mpf(iv.exp(-g*iv.log(iv.mpf(s.b))-k*iv.log(iv.mpf(W.b))).a)
        X = (sm, bg, asm/eta, ab_/eta) if case[1] == '1' else (bg, sm, ab_/eta, asm/eta)
    elif case == 'A3':
        L = cl(s-mpf(0.43), 0, 1); ax, ay = dl+L*p, dl+L*q; X = (cl(1-ax, 0, 1), cl(1-ay, 0, 1), ax/eta, ay/eta)
        if Fl > 0: c = eta*g*F0*iv.mpf(pw(iv.mpf(s.a), 1-2*g).a)*iv.mpf(pw(iv.mpf((X[0]*X[1]).b), -k).a)
    else:
        be = u+cl(iv.mpf(6.4)-u, 0, 7)*p; al = iv.mpf(6.4)*q
        if case == 'C2': al, be = be, al
        X = (cl(1-eta*al, 0, 1), cl(1-eta*be, 0, 1), al, be)
        if Fl > 0: c = eta*g*F0*iv.mpf(max(s.a, 0))
    x, y, al, be = X; Z3 = om*x*y+al*be; Z2 = Z3+al*y; Z1 = Z2+x*be; Zb = om*x*y+al+be+(1-2*eta)*al*be; Z1 = iv.mpf([max(Z1.a, Zb.a), min(Z1.b, Zb.b)])
    c1, c2, c3 = 1+rho-2*eta, cl(1+rho-eta, 0, 9), 1+rho
    dec = lambda Z, a, b: (iv.mpf(max(a.a, 0))*iv.exp((g-2)*iv.log(iv.mpf(Z.b)))+iv.mpf(max(b.a, 0))*iv.exp((g-1)*iv.log(iv.mpf(Z.b)))).a if Z.b > 0 else 0
    if not Z1.a > 0: raise ValueError
    # f1(Z) = g c1 Z^-k - k (1-om) Z^(-1-k).  For fixed parameters f1 increases if c1 <= 0, and otherwise increases and then
    # decreases (f1' = k Z^(-2-k) [(1+k)(1-om) - g c1 Z]), so its minimum over [Z1] is at an endpoint.
    f1 = None; kw = k*cl(1-om, 0, 1)
    for zz in (Z1.a, Z1.b):
        Zi = iv.mpf(zz); t = (pw(Zi, -1-k)*(g*c1*Zi-kw)).a; f1 = t if f1 is None else min(f1, t)
    return (iv.mpf(affine(tau, (iv.mpf(f1)+iv.mpf(dec(Z3, k*om, g*c3))).a, dec(Z2, k*om, g*c2)))+iv.mpf(c.a)-iv.mpf((iv.mpf(0.03125)*(pw(iv.mpf(eta.b), 2*iv.mpf(k.a)) if eta.b > 0 else iv.mpf(0))).b)).a > 0
R5 = [(0.1, .5), (0.08, 1.), (0.1, .5)]
ROOTS = {'N1': [(0, .5), (0, 1), (0, .25), (0, 1)], 'N2': [(0, .5), (0, .5), (.08, 1), (0, .1), (0, 1)], 'N3': [(0, .5), (0, .5), (0, .08), (0, .1), (0, 7)],
         'N4': [(0, .12), (.1, .5), (0, .08), (.1, .5), (0, 7)], 'N5': [(0, .12), (0, .5), (0, .5), (0, 1), (0, .143)], 'N6': [(0, .12)]+R5+[(0, .43)]}
for c_ in ('A1', 'A2', 'A3'): ROOTS[c_] = [(0, .12)]+R5+[(.43, 1), (0, 1), (0, 1)]
for c_ in ('B1', 'B2'): ROOTS[c_] = [(.12, .5)]+R5+[(0, 1)]*3
for c_ in ('C1', 'C2'): ROOTS[c_] = [(.12, .5), (.1, .5), (0, .08), (.1, .5), (0, 6.4), (0, 1), (0, 1)]
