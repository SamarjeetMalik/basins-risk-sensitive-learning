"""Numerical check of formulas and bounds in supplement.tex (version 2) against the model.  NOT a proof.

The formulas were typed into this script separately.  It does not read the .tex file, so it cannot find typing errors there.
It compares most displayed identities with J (60 digits; derivatives by mp.diff), or with F, G, X once those have been compared with J.
It tests the main inequalities at random points that satisfy their hypotheses; some checks can miss small errors.
It does not test every intermediate step.  The box-count checks only add numbers typed here; they do not read the saved boxes.
Every check listed in check_names.txt must run at least once.  Otherwise the script fails.  It also fails if a check is missing from that file, or if a result is not a number.
Run: python -I -B check_supplement_v2.py [N]        (N = draws per group, default 400)"""
import os, random, sys
from mpmath import mp, mpf, diff, log, exp
mp.dps = 60
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
rnd = random.Random(20261201)
U = lambda a=0.0, b=1.0: mpf(rnd.uniform(a, b))
bad = []; cnt = {}; worst = {}
def eq(name, a, b, tol=mpf(10)**-40):
    e = abs(a - b)/(1 + abs(a) + abs(b)); cnt[name] = cnt.get(name, 0) + 1; worst[name] = max(worst.get(name, mpf(0)), e)
    if not e <= tol: bad.append((name, mp.nstr(a, 12), mp.nstr(b, 12)))
def ge(name, a, b, strict=False):
    cnt[name] = cnt.get(name, 0) + 1; s = (a - b)/(1 + abs(a) + abs(b)); worst[name] = min(worst.get(name, mpf(10)), s)
    if not (s > 0 if strict else s >= -mpf(10)**-40): bad.append((name, mp.nstr(a, 12), mp.nstr(b, 12)))

class Mod:
    def __init__(m, g, t, e, r):
        m.g, m.t, m.e, m.r, m.k = g, t, e, r, 1 - g
        m.a = (t, 1 - 2*t, t); m.c = (1 + r - 2*e, 1 + r - e, 1 + r); m.v = (r - e*e, r, r)
    def Q(m, x, y):
        q3 = m.r*x*y + (1 - x)*(1 - y); q2 = q3 + m.e*(1 - x)*y; return q2 + m.e*x*(1 - y), q2, q3
    def val(m, C, x, y): return C*(m.r*x*y)**m.g + sum(a*q**m.g for a, q in zip(m.a, m.Q(x, y)))           # J/S
    def dQ(m, x, y):
        d3 = m.r*y - (1 - y); d2 = d3 - m.e*y; e3 = m.r*x - (1 - x); e2 = e3 + m.e*(1 - x)
        return (d2 + m.e*(1 - y), d2, d3), (e2 - m.e*x, e2, e3)
    def P(m, s): d = 1 - s; p = m.r*s*s + d*d; return p + 2*m.e*s*d, p + m.e*s*d, p
    def n(m, s): d = 1 - s; return (m.e - m.r)*s + (1 - m.e)*d, (m.e - m.r)*s + d, d - m.r*s
    def F(m, s): return sum(a*n*p**-m.k for a, n, p in zip(m.a, m.n(s), m.P(s)))
    def dF(m, s):
        d = 1 - s; dp3 = 2*m.r*s - 2*d; dp = (dp3 + 2*m.e*(d - s), dp3 + m.e*(d - s), dp3); dn = (2*m.e - 1 - m.r, m.e - m.r - 1, -1 - m.r)
        return sum(a*(b*p**-m.k - m.k*n*q*p**(-1 - m.k)) for a, b, p, n, q in zip(m.a, dn, m.P(s), m.n(s), dp))
    def G(m, s): return (1 - 2*m.g)*m.F(s) + s*m.dF(s)
    def R(m, s): return s**(1 - 2*m.g)*m.r**-m.g*m.F(s)
    def Cterm(m, s, x, y): return m.g*s**(1 - 2*m.g)*m.F(s)*(x*y)**-m.k
    def Xg(m, s, x, y):
        return m.Cterm(s, x, y) + sum(a*q**(-1 - m.k)*(m.k*v + m.g*c*q) for a, q, v, c in zip(m.a, m.Q(x, y), m.v, m.c))
pp = lambda z: max(z, mpf(0))

# ---- S2: formulas against J
for i in range(max(20, N//10)):
    m = Mod(U(.03, .97), U(0, .5), U(.05, 1), U(.02, .98)); s, x, y = U(.05, .95), U(.05, .95), U(.05, .95); C = m.R(s)
    eq('R_tau from dJ/dx = 0 on the diagonal', diff(lambda t: m.val(C, t, s), s), mpf(0), mpf(10)**-25)
    eq('R_tau prime = s^-2g rho^-g G', diff(m.R, s), s**(-2*m.g)*m.r**-m.g*m.G(s), mpf(10)**-25)
    eq('X/gamma formula (Xs) against J', diff(lambda a, b: m.val(C, a, b), (x, y), (1, 1))/m.g, m.Xg(s, x, y), mpf(10)**-15)
    eq('D = gamma rho^g z^2g (C - R)', x*diff(lambda t: m.val(C*3, t, x), x), m.g*m.r**m.g*x**(2*m.g)*(3*C - m.R(x)), mpf(10)**-25)
for i in range(N):
    m = Mod(U(.001, .999), U(0, .5), U(.001, 1), U(.001, .999)); s, x, y = U(.01, 1), U(.01, 1), U(.01, 1); q = m.Q(x, y); dx, dy = m.dQ(x, y)
    for k in range(3): eq('Q c - QxQy = varrho', q[k]*m.c[k] - dx[k]*dy[k], m.v[k])
    T = [q[k]**-m.k*(m.c[k] - m.k*dx[k]*dy[k]/q[k]) for k in range(3)]
    eq('form (Tk)', m.Xg(s, x, y), m.Cterm(s, x, y) + sum(a*b for a, b in zip(m.a, T))); ge('Q1 <= 1', mpf(1), q[0])
    n = m.n(s); d = 1 - s; L = (1 - m.t)*m.e - m.r
    for b in (m.t*(n[0] + n[2]) + (1 - 2*m.t)*n[1],): eq('(nsum)', b, s*L + d*(1 - m.t*m.e)); eq('(nsum) second form', b, L + d*(1 - m.e + m.r))
    ge('(low)', m.Xg(s, x, y), m.Cterm(s, x, y) + m.k*(m.r - m.t*m.e**2)*q[0]**(-1 - m.k) + m.g*m.c[1]*q[0]**-m.k)

# ---- S3: rho >= tau eta^2
for i in range(N*12):
    g, t, e = (U(.0001, .999) if i % 2 else U(.0001, .5)), U(0, .5), rnd.choice([U(.001, 1), mpf(1), U(.9, 1)]); r = t*e*e; r = r + (1 - r)*U()**4*mpf('.999')
    if not 0 < r < 1: continue
    m = Mod(g, t, e, r); s = rnd.choice([U(.001, .9999), 1 - U()**3*mpf('.3') - mpf(10)**-9]); x, y = U(.0001, 1), rnd.choice([mpf(1), U(.0001, 1)]); Fv = m.F(s)
    if Fv <= 0: continue
    X = m.Xg(s, x, y); L = (1 - t)*e - r; d = 1 - s
    ge('coopmargin (a)', X, m.k*(r - t*e*e) + g*(1 + r - e), True)
    if L >= 0:
        ge('(Flow) first', Fv, L - d*pp(m.k - mpf(1)/2))
        if d >= r*s: ge('(Flow) second', Fv, L)
    if g >= .5: ge('coopmargin (b)', X, g/2, True)
    else:
        a, b = (x*s, y) if i % 4 < 2 else (y, x*s); ge('coopmargin (c)', m.Xg(s, a, b), g*(1 + g)/3, True)

# ---- S4: bounds on the Q terms; no candidates near the corner
for i in range(N*8):
    g, t, e = U(.5, .9999), U(.0001, .5), U(.001, 1); r = e/2*rnd.choice([U(), U()**6]); m = Mod(g, t, e, r); k = m.k
    x, y = (U(.0001, 1), U(.0001, 1)) if i % 3 else (1 - U()**5*mpf('.5'), 1 - U()**5*mpf('.5'))
    q = m.Q(x, y); dx, dy = m.dQ(x, y); T = [q[j]**-k*(m.c[j] - k*dx[j]*dy[j]/q[j]) for j in range(3)]; bx, by = 1 - x, 1 - y
    bs = 1 + r - 2*e - k*e/(bx + by + r/e) - k*(1 - e)
    ge('terms (a) T3', T[2], (1 - k)*q[2]**-k); ge('terms (a) T2', T[1], (1 - e)*(1 - k)*q[1]**-k); ge('terms (a) T1', T[0], bs*q[0]**-k)
    ge('terms (b) first', q[0], x*y*(r + e*(bx + by)))
    eq('terms (b) identity', x*by + bx*y - (bx + by)*x*y, x*by**2 + y*bx**2)
    if x*y < .25: ge('terms (b) second', q[0], e/2)
    s = rnd.choice([U(.001, 1), 1 - U()**4*min(mpf(1)/2, 3*r)])
    if m.F(s) > 0:
        eB = (r*s*s)**-k - 1 if 1 - s < r*s else mpf(0); cC = (1 - t)*e - r - t*r*eB; ge('terms (c)', m.Cterm(s, x, y), g*cC)
        if eB: cnt['terms (c) with e_B > 0'] = cnt.get('terms (c) with e_B > 0', 0) + 1
def PhiLam(m, s):
    g, e, r, k = m.g, m.e, m.r, m.k; d = 1 - s; m1, m2 = Mod(g, mpf(1)/2, e, r), Mod(g, mpf(0), e, r)      # Phi_1 = 2 rho^g R' at tau = 1/2; Phi_2 = the same at tau = 0
    Ph = [2*s**(-2*g)*z.G(s) for z in (m1, m2)]; P3 = m.P(s)[2]; Pi = (r + 2*e*d + d*d, r + e*d + d*d)
    L1 = 2*k*(e - r)*s*(e - d - r)/Pi[0]*(P3/Pi[0])**k - s**-2*(1 + e + d + r + pp(1 + r - 2*e))
    L2 = 2*k*(e - r)*s*(e*(1 - 2*d) - 2*r)/Pi[1]*(P3/Pi[1])**k - 2*s**-2*(1 + d + r)
    return Ph, (L1, L2), P3
for i in range(N*6):
    k, e, t = rnd.choice([U(1e-6, .051), mpf('.051')]), rnd.choice([U(.0001, 1), mpf(1)]), U(0, .5); w = rnd.choice([U(1e-6, .25), mpf('.25'), U()**8*mpf('.25') + mpf(10)**-20]); r = k*e*e*w
    m = Mod(1 - k, t, e, r); d1 = k*e/4; d = rnd.choice([d1, mpf(0), d1*U(), d1*U()**4]); s = 1 - d; Ph, La, P3 = PhiLam(m, s); _, Lb, _ = PhiLam(m, 1 - d1)
    eq('2 rho^g R prime = 2 tau Phi1 + (1-2tau) Phi2', 2*s**(-2*m.g)*m.G(s), 2*t*Ph[0] + (1 - 2*t)*Ph[1])
    for j in (0, 1): ge('nearK step 1', Ph[j], P3**-k*La[j]); ge('nearK step 2 (Lambda decreases)', La[j], Lb[j])
    ge('nearK step 3: Lambda1 > 0.26', Lb[0], mpf('.26'), True); ge('nearK step 3: Lambda2 > 1.3', Lb[1], mpf('1.3'), True)
    g = 1 - k; n = m.n(s); Pk = m.P(s); dd = 1 - s; S2 = s**-2; f0 = s**(1 - 2*g); dP = (2*r*s - 2*dd + 2*e*(dd - s), 2*r*s - 2*dd + e*(dd - s), 2*r*s - 2*dd)
    X1 = -(2*g - 1)*s**(-2*g)*(n[0]*Pk[0]**-k + n[2]*Pk[2]**-k); X2 = f0*((2*e - 1 - r)*Pk[0]**-k - (1 + r)*Pk[2]**-k)
    X3 = k*f0*n[0]*(-dP[0])*Pk[0]**(-1 - k); X4 = k*f0*n[2]*(-dP[2])*Pk[2]**(-1 - k)
    Y1 = -2*(2*g - 1)*s**(-2*g)*n[1]*Pk[1]**-k; Y2 = -2*f0*(1 + r - e)*Pk[1]**-k; Y3 = 2*k*f0*n[1]*(-dP[1])*Pk[1]**(-1 - k)
    eq('nearK displayed expansion of Phi1', X1 + X2 + X3 + X4, Ph[0]); eq('nearK displayed expansion of Phi2', Y1 + Y2 + Y3, Ph[1])
    if i % 40 == 0 and d > 0:
        q1 = lambda v: v**(1 - 2*g)*(m.n(v)[0]*m.P(v)[0]**-k + m.n(v)[2]*m.P(v)[2]**-k); q2 = lambda v: 2*v**(1 - 2*g)*m.n(v)[1]*m.P(v)[1]**-k
        hh = min(d, mpf(1)/100)*mpf(10)**-20; c2 = lambda q: (q(s + hh) - q(s - hh))/(2*hh)
        eq('nearK expansion of Phi1 against a difference quotient', c2(q1), X1 + X2 + X3 + X4, mpf(10)**-12); eq('nearK expansion of Phi2 against a difference quotient', c2(q2), Y1 + Y2 + Y3, mpf(10)**-12)
    ge('nearK step 1: n1 + n3^+', e + 2*(1 - e)*d, n[0] + pp(n[2])); ge('nearK step 1: first term', X1, -S2*(e + d)*P3**-k)
    ge('nearK step 1: second term', X2, -S2*(pp(1 + r - 2*e) + 1 + r)*P3**-k); ge('nearK step 1: P1 part', X3, 2*k*(e - r)*s*(e - d - r)*(r + 2*e*d + d*d)**(-1 - k)); ge('nearK step 1: P3 part', X4, mpf(0))
    ge('nearK step 1: first two terms of Phi2', Y1 + Y2, -2*S2*(1 + d + r)*P3**-k); ge('nearK step 1: third term of Phi2', Y3, 2*k*(e - r)*s*(e*(1 - 2*d) - 2*r)*(r + e*d + d*d)**(-1 - k))
    s1 = 1 - d1; h = lambda b: (w*s1**2 + k/16)**k/(w + b + k/16)**(1 + k)
    eq('nearK substitution 1', Lb[0] + s1**-2*(1 + e + d1 + r + pp(1 + r - 2*e)), 2*(1 - k*e*w)*s1*(1 - k/4 - k*e*w)*h(mpf(1)/2))
    eq('nearK substitution 2', Lb[1] + 2*s1**-2*(1 + d1 + r), 2*(1 - k*e*w)*s1*(1 - k*e/2 - 2*k*e*w)*h(mpf(1)/4))

# ---- S5: near gamma = 1
def near(k, t, e, w, u, al, be):
    g = 1 - k; r = k*e*e*w; s, x, y = 1 - k*e*u, 1 - k*e*al, 1 - k*e*be; c1, c2, c3 = 1 + r - 2*e, 1 + r - e, 1 + r
    p1, p2, p3 = w*s*s + 2*s*u + k*u*u, w*s*s + s*u + k*u*u, w*s*s + k*u*u
    m1, m2, m3 = s - k*e*w*s + k*(1 - e)*u, s - k*e*w*s + k*u, u - e*w*s; z3 = w*x*y + k*al*be; z2 = z3 + al*y; z1 = z2 + x*be
    f = t*(m1*p1**-k + k*m3*p3**-k) + (1 - 2*t)*m2*p2**-k
    G = -e*(1 - 2*k)*f + s*t*(2*m1**2*p1**(-1 - k) - c1*p1**-k - c3*p3**-k + 2*k*k*m3**2*p3**(-1 - k)) + s*(1 - 2*t)*(m2*(2*m2 - 1)*p2**(-1 - k) - c2*p2**-k)
    xi = (1 - k)*s**(1 - 2*g)*e*f*(x*y)**-k + t*((1 - k)*c1*z1**-k - (1 - k*w)*z1**(-1 - k)) + (1 - 2*t)*((1 - k)*c2*z2**-k + k*w*z2**(-1 - k)) + t*((1 - k)*c3*z3**-k + k*w*z3**(-1 - k))
    return dict(locals())
for i in range(N*6):
    k = rnd.choice([U(1e-5, .0509), U()**6*mpf('.05') + mpf(10)**-12]); t, e = rnd.choice([U(0, .5), mpf(1)/2]), rnd.choice([U(.001, 1), mpf(1)])
    w, u = 4*rnd.choice([U(), U()**6]) + mpf(10)**-12, 4*rnd.choice([U(), U()**6]) + mpf(10)**-12; al, be = u + (4 - u)*U()**2, 4*U()**2
    if i % 2: al, be = be, al
    if w <= .25 and u <= .25 or w + al + be >= 4: continue
    v = near(k, t, e, w, u, al, be); g, r, s, x, y = v['g'], v['r'], v['s'], v['x'], v['y']; m = Mod(g, t, e, r); sc = k*e*e
    eq('(unitsone) F', m.F(s), e*sc**-k*v['f']); eq('(unitsone) G', m.G(s), sc**-k*v['G']); eq('(unitsone) X', m.Xg(s, x, y), sc**-k*v['xi'])
    for j in range(3): eq('(unitsone) Q_k, P_k, n_k', m.Q(x, y)[j], sc*v['z%d' % (j + 1)]); eq('(unitsone) Q_k, P_k, n_k', m.P(s)[j], sc*v['p%d' % (j + 1)]); eq('(unitsone) Q_k, P_k, n_k', m.n(s)[j], (e, e, k*e)[j]*v['m%d' % (j + 1)])
    Sg, q, Th, p10, p20 = al + be, al*be, w + al + be, w + 2*u, w + u; p1, p2, p3, m1, m2, m3, z1, z3 = (v[n] for n in 'p1 p2 p3 m1 m2 m3 z1 z3'.split())
    d1, d2 = (1 - 2*e)*u*u - e*u*w*(1 + s), (1 - e)*u*u - e*u*w*(1 + s); d3 = (1 - 2*e)*q - w*(e*Sg - k*e*e*q); mu1, mu2 = (1 - 2*e)*u - e*w*s, (1 - e)*u - e*w*s
    b1, b2 = 2*s*m1*mu1 + 2*(mu1 - e*u*m1), 2*s*m2*mu2 + mu2 - e*u*m2; N1, N2 = 2*s*m1**2, s*m2*(2*m2 - 1)
    for nm, A, B in (('p1', p1, p10 + k*d1), ('p2', p2, p20 + k*d2), ('z1', z1, Th + k*d3), ('m1', m1, 1 + k*mu1), ('m2', m2, 1 + k*mu2), ('N1', N1, 2 + k*b1), ('N2', N2, 1 + k*b2)): eq('kappa-polynomials ' + nm, A, B)
    W = v['xi'] + v['G']; W0 = t*(2/p10 - 1/Th) + (1 - 2*t)/p20; eq('(W0) two forms', W0, t*(w + 2*(Sg - u))/(p10*Th) + (1 - 2*t)/p20)
    pc = w/(w + k); Zb = w*s + k*q; ch = w/Zb
    eq('(pcoord)', ch, pc/(pc*s + (1 - pc)*q)); eq('(pcoord)', p3/Zb, (pc*s*s + (1 - pc)*u*u)/(pc*s + (1 - pc)*q)); eq('(pcoord)', k/p3, (1 - pc)/(pc*s*s + (1 - pc)*u*u)); eq('(pcoord)', w/k, pc/(1 - pc))
    if v['f'] > 0:
        Lk = lambda Y: (1 - Y**-k)/k; c1, c2, c3 = v['c1'], v['c2'], v['c3']; br = lambda p: e*u - 1 - (1 - k)*Lk(z1) + s*Lk(p)
        T1 = c1*br(p1) + b1/p1 - 2*d1/(p1*p10) - N1/p1*Lk(p1) + w/z1 + d3/(z1*Th) + (1 - k*w)*Lk(z1)/z1
        T2 = c2*br(p2) + b2/p2 - d2/(p2*p20) - N2/p2*Lk(p2); T3 = c3*(e*u - 1) + ch + ((1 - k)*c3 + k*ch)*log(p3/Zb) + 2*s*k*m3**2/p3
        T4 = e*(1 + (1 - k)*(1 - 2*k)*e*u); fa = m1*p1**-k - k*pp(e*w - u)*p3**-k; fb = m2*p2**-k
        ge('Lemma Wlow', W/k, W0/k + t*(T1 + p3**-k*T3 + T4*fa) + (1 - 2*t)*(T2 + T4*fb))
        g1 = c1*((1 - k)*z1**-k - s*p1**-k) + N1*p1**(-1 - k) - (1 - k*w)*z1**(-1 - k); eq('Wlow p1 group is exact', g1, 2/p10 - 1/Th + k*T1)
        g2 = c2*((1 - k)*z1**-k - s*p2**-k) + N2*p2**(-1 - k); eq('Wlow p2 group is exact', g2, 1/p20 + k*T2)
        ge('p3 >= kappa/16 (10^-290 paragraph)', p3, k/16); ge('p s^2 + (1-p) u^2 >= 0.06', pc*s*s + (1 - pc)*u*u, mpf('.06'))
        if v['G'] <= 0: ge('nearone at sampled points with f > 0 >= g: W > kappa/4', W, k/4, True)
for i in range(N*10):
    k, e, t = rnd.choice([U(1e-6, .051), mpf('.051')]), rnd.choice([U(.001, 1), mpf(1), U(.5, 1)]), rnd.choice([U(.0001, .5), mpf(1)/2]); r = t*e*e*rnd.choice([U(), U()**8, mpf('.999999')]) + mpf(10)**-30
    if r >= t*e*e: continue
    m = Mod(1 - k, t, e, r); s = rnd.choice([U(.001, .9999), 1 - U()**5*mpf('.3') - mpf(10)**-12]); x, y = rnd.choice([(U(.0001, 1), U(.0001, 1)), (1 - U()**6*mpf('.9'), 1 - U()**6*mpf('.9'))])
    if m.F(s) > 0 and r/(k*e*e) + (1 - x)/(k*e) + (1 - y)/(k*e) >= 4: ge('Lemma farone', m.Xg(s, x, y), mpf('.07'), True)

# Lemma Wlow on its full stated range (kappa up to 1/2, no bound on psi + alpha + beta), and dp_k/du in both units
for i in range(N*8):
    k, t, e = rnd.choice([U(1e-5, .5), mpf('.5')]), rnd.choice([U(0, .5), mpf(1)/2, mpf(0)]), rnd.choice([U(.001, 1), mpf(1)]); w, u = 12*U()**3 + mpf(10)**-9, 12*U()**3 + mpf(10)**-9; al, be = u + 8*U()**3, 12*U()**3
    if i % 2: al, be = be, al
    if k*e*max(u, al, be) >= 1 or k*e*e*w >= 1: continue
    v = near(k, t, e, w, u, al, be); s, p1, p2, p3, m1, m2, m3, z1 = (v[n] for n in 's p1 p2 p3 m1 m2 m3 z1'.split())
    if min(s, v['x'], v['y'], m1, m2, p1, p2, v['f']) <= 0: continue
    Sg, q, Th, p10, p20 = al + be, al*be, w + al + be, w + 2*u, w + u; d1, d2 = (1 - 2*e)*u*u - e*u*w*(1 + s), (1 - e)*u*u - e*u*w*(1 + s); d3 = (1 - 2*e)*q - w*(e*Sg - k*e*e*q)
    mu1, mu2 = (1 - 2*e)*u - e*w*s, (1 - e)*u - e*w*s; b1, b2 = 2*s*m1*mu1 + 2*(mu1 - e*u*m1), 2*s*m2*mu2 + mu2 - e*u*m2; N1, N2 = 2*s*m1**2, s*m2*(2*m2 - 1); Zb = w*s + k*q; ch = w/Zb
    Lk = lambda Y: (1 - Y**-k)/k; c1, c2, c3 = v['c1'], v['c2'], v['c3']; br = lambda p: e*u - 1 - (1 - k)*Lk(z1) + s*Lk(p); W0 = t*(2/p10 - 1/Th) + (1 - 2*t)/p20
    T1 = c1*br(p1) + b1/p1 - 2*d1/(p1*p10) - N1/p1*Lk(p1) + w/z1 + d3/(z1*Th) + (1 - k*w)*Lk(z1)/z1; T2 = c2*br(p2) + b2/p2 - d2/(p2*p20) - N2/p2*Lk(p2)
    T3 = c3*(e*u - 1) + ch + ((1 - k)*c3 + k*ch)*log(p3/Zb) + 2*s*k*m3**2/p3; T4 = e*(1 + (1 - k)*(1 - 2*k)*e*u); fa = m1*p1**-k - k*pp(e*w - u)*p3**-k; fb = m2*p2**-k
    ge('Lemma Wlow, full stated range', (v['xi'] + v['G'])/k, W0/k + t*(T1 + p3**-k*T3 + T4*fa) + (1 - 2*t)*(T2 + T4*fb))
    if i % 20 == 0:
        P_ = lambda h: (lambda S: (w*S*S + 2*S*h + k*h*h, w*S*S + S*h + k*h*h, w*S*S + k*h*h))(1 - k*e*h)
        for j, ex in enumerate((2*m1, 2*m2 - 1, 2*k*m3)): eq('dp_k/du, units of kappa eta', diff(lambda h: P_(h)[j], u), ex, mpf(10)**-25)
        r = e*e*w; S = 1 - e*u
        if 0 < S and r < 1:
            n1, n2, n3 = S*(1 - e*w) + (1 - e)*u, S*(1 - e*w) + u, u - e*w*S; R_ = lambda h: (lambda Z: (w*Z*Z + 2*Z*h + h*h, w*Z*Z + Z*h + h*h, w*Z*Z + h*h))(1 - e*h)
            for j, ex in enumerate((2*n1, 2*n2 - 1, 2*n3)): eq('dp_k/du, units of eta', diff(lambda h: R_(h)[j], u), ex, mpf(10)**-25)
# Lemma on finitely many zeros: F(0), and the identities at a complex zero of P_3 (gamma = 1/2)
for i in range(N):
    g, t, e, r = U(.01, .99), U(0, .5), rnd.choice([U(.001, 1), mpf(1)]), U(.001, .999); m = Mod(g, t, e, r); eq('finite zeros: F(0) = 1 - tau eta', m.F(mpf(0)), 1 - t*e)
    s0 = (1 + mp.sqrt(mp.mpc(-r)))/(1 + r); d0 = 1 - s0; eq('finite zeros: P_3 = 0 at s_0', r*s0*s0 + d0*d0, mp.mpc(0)); eq('finite zeros: delta_0 = i sqrt(rho) s_0', d0, -mp.mpc(0, 1)*mp.sqrt(r)*s0)
    eq('finite zeros: P_2 and P_1 at s_0', m.P(s0)[1], e*s0*d0); eq('finite zeros: P_2 and P_1 at s_0', m.P(s0)[0], 2*e*s0*d0); eq('finite zeros: n_3 at s_0', m.n(s0)[2], (-mp.mpc(0, 1)*mp.sqrt(r) - r)*s0)
    ge('finite zeros: n_3, P_1 and P_2 are non-zero at s_0', min(abs(d0 - r*s0), abs(e*s0*d0), abs(2*e*s0*d0)), mpf(10)**-40, True)

# ---- S6: units of eta
def eta_units(g, t, e, w, u, al, be):
    k = 1 - g; r = e*e*w; s, x, y = 1 - e*u, 1 - e*al, 1 - e*be; c = (1 + r - 2*e, 1 + r - e, 1 + r); a = (t, 1 - 2*t, t); P = 1 - 2*g
    p = (w*s*s + 2*s*u + u*u, w*s*s + s*u + u*u, w*s*s + u*u); n = (s*(1 - e*w) + (1 - e)*u, s*(1 - e*w) + u, u - e*w*s)
    z3 = w*x*y + al*be; z2 = z3 + al*y; z = (z2 + x*be, z2, z3); Fh = sum(i*j*q**-k for i, j, q in zip(a, n, p))
    Ea = 2*k*n[0]**2*p[0]**(-1 - k) - c[0]*p[0]**-k + 2*k*n[2]**2*p[2]**(-1 - k) - c[2]*p[2]**-k; Eb = k*n[1]*(2*n[1] - 1)*p[1]**(-1 - k) - c[1]*p[1]**-k
    E = t*Ea + (1 - 2*t)*Eb; Gh = e*P*Fh + s*E
    Ga = p[0]**(-1 - k)*(2*k*s*(1 - w) + P*(1 - e)*p[0]) - p[2]**(-1 - k)*(2*k*s*w - P*p[2]); Gb = p[1]**(-1 - k)*(k*s*(n[1]**2 - w) - (g - k*e*n[1])*p[1])
    Xh = e*g*s**(1 - 2*g)*Fh*(x*y)**-k + sum(i*q**(-1 - k)*(k*v + g*j*q) for i, q, v, j in zip(a, z, (w - 1, w, w), c))
    return locals()
for i in range(N*4):
    g, t, e = U(.0001, .999), U(0, .5), U(.001, 1); w = min(U(0, 1.5), mpf('.999')/e**2) + mpf(10)**-9; mx = (1 - mpf(10)**-6)/e; u, al, be = min(8*U()**2, mx*U()), min(8*U()**2, mx*U()), min(8*U()**2, mx*U())
    if e*e*w >= 1: continue
    v = eta_units(g, t, e, w, u, al, be); m = Mod(g, t, e, v['r']); s, k = v['s'], v['k']
    eq('(unitseta) F', m.F(s), e**(1 - 2*k)*v['Fh']); eq('(unitseta) G', m.G(s), e**(-2*k)*v['Gh']); eq('(unitseta) X', m.Xg(s, v['x'], v['y']), e**(-2*k)*v['Xh'])
    eq('(Gform)', v['Gh'], t*v['Ga'] + (1 - 2*t)*v['Gb'])
    p, n, c = v['p'], v['n'], v['c']; b = mp.sqrt(p[2]); h = u/b; mb = h - e*b*(1 - h*h)/s; Pi = (b + 2*s*h)**(2*k)*p[0]**(1 - k)
    eq('corner coordinates', p[0], b*(b + 2*s*h)); eq('corner coordinates', p[1], b*(b + s*h)); eq('corner coordinates', n[2]/b, mb); eq('corner coordinates', w*s*s, b*b*(1 - h*h))
    eq('N1 formula for E_a', p[0]**(1 + k)*v['Ea'], 2*k*n[0]**2 - c[0]*p[0] - Pi*(c[2] - 2*k*mb**2)); eq('N1 formula for E_b', p[1]**(1 + k)*v['Eb'], k*n[1]*(2*n[1] - 1) - c[1]*p[1])
    eq('K formula for G_a', p[0]**(1 + k)*v['Ga'], s*(2*k*n[0]**2 - c[0]*p[0] - Pi*(c[2] - 2*k*mb**2)) - e*(2*g - 1)*(n[0]*p[0] + n[2]*Pi))
    eq('K formula for G_b', p[1]**(1 + k)*v['Gb'], s*(k*n[1]*(2*n[1] - 1) - c[1]*p[1]) - e*(2*g - 1)*n[1]*p[1])
    if 0 < w < t and max(al, be) > 0 and v['Fh'] > 0 and e < 1:
        rh = g*(1 - e) - k*t/max(al, be)
        if rh >= 0: ge('Lemma far (eta units)', m.Xg(s, v['x'], v['y']), rh, True)
        c2 = 1 + v['r'] - e; kq = k/4
        if (g*c2 - kq)*v['z'][0] > k*max(t - w, 0): ge('last test gives X/gamma > kappa/4', m.Xg(s, v['x'], v['y']), kq, True)

# ---- S7: units of sqrt(rho)
for i in range(N*6):
    g, t = U(.0001, mpf(3)/32), U(0, .5); e = U(0.01, 3.1); l = U(1e-4, .74)*rnd.choice([1, U()]); r, eta = l*l, e*l
    if eta > 1 or t*e*e > 1: continue
    m = Mod(g, t, eta, r); k = m.k; u = min(U(0, 3), (1 - mpf(10)**-6)/l); s = 1 - l*u; al, be = min(U(0, 4), 1/l*U()), min(U(0, 4), 1/l*U()); x, y = 1 - l*al, 1 - l*be; P = 1 - 2*g; V = u + (e - l)*s
    p = (s*s + 2*e*s*u + u*u, s*s + e*s*u + u*u, s*s + u*u)
    Ga = p[0]**(-1 - k)*(2*k*s*(e*e - 1) + P*(1 - e*l)*p[0]) - p[2]**(-1 - k)*(2*k*s - P*p[2]); Gb = p[1]**(-1 - k)*(k*s*(V*V - 1) - (g - k*l*V)*p[1])
    eq('(Gell)', m.G(s), l**(-2*k)*(t*Ga + (1 - 2*t)*Gb))
    z3 = x*y + al*be; z2 = z3 + e*al*y; z = (z2 + e*x*be, z2, z3)
    for j in range(3): eq('Q_k = l^2 z_k', m.Q(x, y)[j], r*z[j])
    Y = t*(k*(1 - e*e) + g*m.c[0]*z[0])/z[0]**(1 + k) + (1 - 2*t)*(k + g*m.c[1]*z[1])/z[1]**(1 + k) + t*(k + g*m.c[2]*z[2])/z[2]**(1 + k)
    eq('(Xell) without the C term', m.Xg(s, x, y) - m.Cterm(s, x, y), l**(-2*k)*Y)
    if 4*l < 1 and l*u < 1:
        T = U(float(4*l), 1); c = U(); o = 1 - l*u*c; rr, H = l/T, T*l; lo = 1 - T; big, small = e*o, e*rr*u*c*lo
        for first in (True, False):
            xx, yy = (lo, o) if first else (o, lo)
            if min(xx, yy) <= 0: continue
            h3 = rr*lo*o + u*c; h2 = h3 + (big if first else small); h1 = h2 + (small if first else big); q = m.Q(xx, yy)
            for A, B in zip(q, (h1, h2, h3)): eq('Q_k = H zhat_k', A, H*B)
            T1 = k*(t*(1 - e*e)*h1**(-1 - k) + (1 - 2*t)*h2**(-1 - k) + t*h3**(-1 - k)); T2 = t*m.c[0]*h1**-k + (1 - 2*t)*m.c[1]*h2**-k + t*m.c[2]*h3**-k
            nc = m.Xg(s, xx, yy) - m.Cterm(s, xx, yy); eq('(twoterm) without the C term', nc, H**g*T1/T**2 + g*H**-k*T2)
            if T1 > 0 and T2 > 0: ge('(twocase)', nc, min(T1/(2*T*T), g*2**(k/g)*T2))

# ---- constants quoted in the text
g = mpf(3)/32; ge('gamma 2^(kappa/gamma) > 70 at 3/32', g*2**((1 - g)/g), mpf(70), True)
ge('0.12*0.92 - 0.44/6.4 - 1e-14 > 0.041', mpf('.12')*mpf('.92') - mpf('.44')/mpf('6.4') - mpf(10)**-14, mpf('.041'), True)
ge('0.9 - 1.65/2 >= 0.075', mpf('.9') - mpf('1.65')/2, mpf('.075'))
ge('0.74^2 > 1/2 + 1/29', mpf('.74')**2, mpf(1)/2 + mpf(1)/29, True); ge('0.0345 > 1/29', mpf('.0345'), mpf(1)/29, True)
ge('double(3.163)^2 > 10.001', mpf(3.163)**2, mpf('10.001'), True); ge('10.001 > 1/double(0.1)', mpf('10.001'), 1/mpf(0.1), True)
kk = 1 - mpf(0.95); ge('1 - gamma-bar < 0.0509', mpf('.0509'), kk, True); ge('corner of (K) fits: kappa/4 + kappa^2/16 < b0^2', mpf(0.45)**2, mpf(1)/8 + mpf(1)/64, True)
eq('box total', mpf(28283519 + 20649757 + 483000 + 1089850), mpf(50506126))
for a, b, c, d, f in ((28283519, 12544509, 15674036, 51925, 13049), (20649757, 11045890, 9542674, 61193, 0), (483000, 56263, 320094, 106643, 0), (1089850, 84375, 887199, 118276, 0)): eq('rows of the run table add up', mpf(a), mpf(b + c + d + f))
eq('rows of the region table add up', mpf(451 + 766449 + 35066 + 14155 + 1 + 96 + 3869418 + 8799594 + 7135017 + 29510), mpf(20649757))

for n in cnt: print('%-58s %7d checks   worst %s' % (n, cnt[n], mp.nstr(worst[n], 3) if n in worst else '-'))
names = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_names.txt')
need = [l.rstrip('\n') for l in open(names) if l.strip()]
empty = [n for n in need if not cnt.get(n)]; extra = sorted(set(cnt) - set(need))
print('expected checks', len(need), '| groups run', len(cnt), '| failures', len(bad), '| expected checks that tested nothing:', empty, '| checks missing from check_names.txt:', extra)
for b in bad[:15]: print('FAIL', b)
sys.exit(1 if bad or empty or extra else 0)
