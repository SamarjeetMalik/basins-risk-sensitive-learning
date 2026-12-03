"""Compares prove.cpp's labels and bounds with 50-digit values.  All charts and formulas are typed here again, from the statements in prove.cpp, using raw Q_j and derivative-free formulas checked in ../hand/identities.py."""
import sys, math, collections
from mpmath import mp, mpf
mp.dps = 50
OM0, ET0, S0 = mpf(13)/128, mpf(5)/64, mpf(27)/64
def raw(g, t, eta, rho, s):
    k = 1-g; dl = 1-s; A3 = rho*s*s+dl*dl; A2 = A3+eta*s*dl; A1 = A2+eta*s*dl; m1 = (eta-rho)*s+(1-eta)*dl; m3 = dl-rho*s; V = dl+(eta-rho)*s
    F = t*(m1*A1**-k+m3*A3**-k)+(1-2*t)*V*A2**-k
    E = t*(2*k*m1**2*A1**(-1-k)-(1+rho-2*eta)*A1**-k+2*k*m3**2*A3**(-1-k)-(1+rho)*A3**-k)+(1-2*t)*(k*V*(2*V-eta)*A2**(-1-k)-(1+rho-eta)*A2**-k)   # dF/ds
    return F, (1-2*k)*F-s*E, E                                            # T = (1-2k) F - s E
def X(g, t, eta, rho, F, s, a, b):
    k = 1-g; x, y = 1-a, 1-b; q3 = rho*x*y+a*b; q2 = q3+eta*a*y; q1 = q2+eta*x*b
    return g*F*s**(1-2*g)*(x*y)**-k+t*(k*(rho-eta*eta)+g*(1+rho-2*eta)*q1)*q1**(-1-k)+(1-2*t)*(k*rho+g*(1+rho-eta)*q2)*q2**(-1-k)+t*(k*rho+g*(1+rho)*q3)*q3**(-1-k)
st = collections.defaultdict(collections.Counter); gap = {}
for ln in sys.stdin:
    cs, code, ns, xm, *P = ln.split(); code = int(code); ns = float.fromhex(ns); xm = float.fromhex(xm); p = [mpf(float.fromhex(q)) for q in P]; c0 = cs[0]; sw = len(cs) > 1 and cs[1] == '2' and c0 != 'K'; C = st[cs]; C['boxes'] += 1; C[f'code{code}'] += 1
    g = p[0]; k = 1-g; valid = g > 0; pts = None; N = mpf(1); skip = False
    if cs in ('K1', 'K2'):
        eta, b, f = p[1:]; v = b*f; om = b*b*(1-f*f); t = None
        if not (eta > 0 and om > 0): C['outside'] += 1; continue
        s = 1/(1+eta*v); rho = om*eta*eta; inside = rho < 1 and (cs == 'K1' or (om <= k/4 and v <= mpf('0.3')*k))
        if not inside or v <= 0: C['outside'] += 1; continue
        if code == 1: C['BAD'] += 1; print('EMPTY', ln)
        # T for every tau: bracket signs of the two parts
        for tt in (mpf(0), mpf(1)/2):
            T = raw(g, tt, eta, rho, s)[1]
            if code == 2 and not T < 0: C['BAD'] += 1; print('NS', ln)
        # bound itself: ns <= min(c13, c2)
        A1 = om+2*v+v*v; A2 = om+v+v*v; A3 = om+v*v; w = eta**(2*k)*s**(2*k)
        Th = raw(g, mpf(1)/2, eta, rho, s)[1]*w*2; Tb = raw(g, mpf(0), eta, rho, s)[1]*w      # T^ in v-units: f'(p) = s^(2k) T; tau-part and Q-part
        lim = min(-Th*A1**(1+k), -Tb*A2**(1+k))
        if ns > lim+abs(lim)*mpf(10)**-40: C['BAD'] += 1; print('BOUND', ln, lim)
        C['pts'] += 1; continue
    t = p[1]
    if c0 in 'RPQ' or cs == 'S':
        e = p[2]
        if cs == 'S': NN, th = p[3:]; l = NN*(1-th); dl = NN*th; N = NN
        elif c0 == 'R': l, z = p[3:5]; dl = l*z; N = l
        elif c0 == 'P': l, al, tt = p[3:6]; z = tt*min(al, mpf(1.34)); dl = l*z; N = l
        else: a_, r, z, c = p[3:]; l = r*a_; dl = l*z; N = l
        eta = e*l; rho = l*l
        valid = g > 0 and 0 < eta <= 1 and 0 < rho < 1 and 0 < dl < 1 and t*e*e <= 1 and rho-t*eta**2 < mpf(1)/29
        if not valid: C['outside'] += 1; continue
        s = 1-dl
        if c0 == 'R': M = z+(mpf(1.34)-z)*p[5]; m = z+(M-z)*p[6]; pts = (l*M, l*m)
        elif c0 == 'P': pts = (l*al, l*z*p[6])
        elif c0 == 'Q': pts = (a_, l*z*c)
        M_ = mpf(1)/32
    elif cs in ('M8', 'MM', 'S0'):
        NN, th = p[3:]; eta = NN*(1-th); dl = NN*th; om = p[2] if cs != 'S0' else OM0+(t-OM0)*p[2]
        rho = om*eta*eta
        if not (g > 0 and 0 < eta <= 1 and 0 < dl < 1 and 0 < rho < 1): C['outside'] += 1; continue
        s = 1-dl; v = dl/(eta*s); N = NN
        if cs != 'S0' and (om+v*v < mpf(1)/16 or (cs == 'MM' and eta <= ET0 and dl/eta >= 6)): C['outside'] += 1; continue
        if cs == 'S0' and eta > ET0 and s > S0: C['outside'] += 1; continue
    else:
        eta = p[3]; om = (t*p[2] if c0 in 'HJ' else OM0+(t-OM0)*p[2]); rho = om*eta**2; M_ = k/4 if c0 in 'HJ' else mpf(1)/32; N = eta
        if not (g > 0 and eta > 0 and rho > 0 and t > 0): C['outside'] += 1; continue
        if c0 in 'CJ': u = p[4]; dl = eta*u; U = 6 if c0 == 'C' else mpf(1.25); mx = U-(U-u)*p[5]; pts = (eta*mx, eta*mx*p[6])
        else:
            s = p[4]; dl = 1-s
            if c0 == 'E': hi = s-(s-S0)*p[5]; lo = hi-(hi-S0)*p[6]
            else: lo = s*p[5]; hi = 1-(dl*p[6] if c0 == 'A' else (1-lo)*p[6])
            pts = (1-lo, 1-hi)
        if not 0 < dl < 1: C['outside'] += 1; continue
        s = 1-dl
        if c0 in 'HJ' and om <= k/4 and dl/(eta*s) <= mpf('0.3')*k: C['outside'] += 1; continue
    if pts and (max(pts) >= 1): C['outside'] += 1; continue
    if pts and min(1-q for q in pts) > s*(1+mpf(10)**-40) and c0 in 'CJ': C['above s'] += 1; continue
    if code == 1: C['BAD'] += 1; print('EMPTY', ln); continue
    F, T, E = raw(g, t, eta, rho, s)
    if not F > 0: C['F<=0'] += 1; continue
    C['pts'] += 1
    if code == 5: C['BAD'] += 1; print('FNEG', ln)
    if code == 2 and not T < 0: C['BAD'] += 1; print('NS', ln)
    w = N**(2*k)
    if math.isfinite(ns):
        lim = max(-T*w, E*w) if g <= .5 else -T*w
        C['ns checked'] += 1
        if ns > lim+abs(lim)*mpf(10)**-40: C['BAD'] += 1; print('NSBOUND', ln, lim)
    if pts:
        a, b = pts if not sw else pts[::-1]
        if a*b+rho*(1-a)*(1-b) <= 0: continue
        x = X(g, t, eta, rho, F, s, a, b)
        if code in (3, 4) and not x > M_: C['BAD'] += 1; print('X', ln, x, M_)
        if code != 2 and math.isfinite(xm) and c0 != 'Q':
            C['x checked'] += 1; lim = (x-M_)*w
            if xm > lim+abs(lim)*mpf(10)**-40: C['BAD'] += 1; print('XBOUND', ln, lim)
        if code == 3 and c0 == 'Q': C['x checked'] += 1; C['BAD'] += not mpf(xm) <= x-M_
tot = collections.Counter()
for cs, C in st.items(): print(cs, dict(C)); tot += C
print('TOTAL points', tot['pts'], 'ns bounds', tot['ns checked'], 'x bounds', tot['x checked'], 'VIOLATIONS', tot['BAD'])
