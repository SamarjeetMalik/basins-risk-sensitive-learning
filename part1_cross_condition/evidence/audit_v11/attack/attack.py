"""Searches for counterexamples (float differential evolution; every reported best is recomputed at 60 digits with separate code, after moving s inside G_R <= 0, F_R > 0).
Coordinates are chosen so that T >= 0 (saddle-type point) and F > 0 are enforced by penalties.  Usage: attack.py SEED NSEEDS"""
import numpy as np, sys
from scipy.optimize import differential_evolution as DE
from mpmath import mp, mpf
mp.dps = 60
sd0, ns = int(sys.argv[1]), int(sys.argv[2])
def core(g, t, eta, rho, s, dl, M=np):
    k = 1-g; A3 = rho*s*s+dl*dl; A2 = A3+eta*s*dl; A1 = A2+eta*s*dl; m1 = (eta-rho)*s+(1-eta)*dl; m3 = dl-rho*s; V = dl+(eta-rho)*s
    F = t*(m1*A1**-k+m3*A3**-k)+(1-2*t)*V*A2**-k
    D3 = (1-2*k)*dl**2+2*k*rho*dl*s+rho*s*s; D2 = (1-2*k)*dl**2+(eta*(1-3*k)+2*k*rho)*dl*s+(rho-k*eta*(eta-rho))*s*s
    D1 = (1-eta)*(1-2*k)*dl**2+2*(eta*(1-eta)*(1-k)-k*(eta-rho))*dl*s+((1-eta)*rho-2*k*eta*(eta-rho))*s*s
    T = t*(D1*A1**(-1-k)+D3*A3**(-1-k))+(1-2*t)*D2*A2**(-1-k)
    return F, T
def X(g, t, eta, rho, F, s, a, b):                                       # X/(S gamma) at x = 1-a, y = 1-b
    k = 1-g; x, y = 1-a, 1-b; q3 = rho*x*y+a*b; q2 = q3+eta*a*y; q1 = q2+eta*x*b
    return g*F*s**(1-2*g)*(x*y)**-k+t*(k*(rho-eta*eta)+g*(1+rho-2*eta)*q1)*q1**(-1-k)+(1-2*t)*(k*rho+g*(1+rho-eta)*q2)*q2**(-1-k)+t*(k*rho+g*(1+rho)*q3)*q3**(-1-k)
D = 1.3
def make(rng):
    glo, ghi, side, region, obj = rng
    def dec(p):
        g = glo+(ghi-glo)*p[0] if glo > 0 else ghi*10**(-6*(1-p[0])) if p[7] < .5 else ghi*p[0]
        t = .5*(1-p[1]**3) if p[7] < .8 else .5*p[1]; eta = 10**(-4*p[2]**2)
        r0 = t*eta*eta
        if side == 'ge': rho = r0+(1-r0)*10**(-9*(1-p[3]))
        elif side == 'strip': rho = r0+10**(-9*p[3])/29.0001
        elif side == 'near': rho = r0*(1+10**(-1-9*p[3])*(1 if p[7] < .5 else -1))
        elif side == 'gap': rho = r0+1/29+(1-r0-1/29)*p[3]
        else: rho = r0*10**(-4*p[3]**2)*(1-1e-12)
        l = np.sqrt(rho)
        dl = l*10**(3*p[4]-2.3) if p[8] < .6 else 10**(-5*p[4])
        return g, t, eta, rho, dl
    def f(p):
        with np.errstate(all='ignore'):
            g, t, eta, rho, dl = dec(p)
            if not (0 < rho < 1 and 0 < dl < 1 and 0 < eta <= 1 and g > 0): return 1e3
            s = 1-dl; F, T = core(g, t, eta, rho, s, dl)
            if not F > 0: return 500+min(-F, 100)
            if region != 'any' and T < 0: return 200+min(-T/(abs(T)+1)+np.log1p(-T), 200)
            pts = points(region, p, dl, rho)
            if not pts: return 150.
            v = min(obj(g, t, eta, rho, F, s, a, b) for a, b in pts)
            return v if np.isfinite(v) else 140.
    return f, dec
def points(region, p, dl, rho):
    s = 1-dl; o = []
    if region == 'cross': a = 1-s*(1-p[5]) if p[6] < .5 else dl+(1-dl)*10**(-6*p[5]); b = dl*(2*p[6] % 1)
    elif region == 'low': a = 1-s*p[5]**4 if p[9] < .5 else dl+s*p[5]; b = p[6] if p[9] > .3 else 1-p[6]**6
    elif region == 'any': a = p[5]; b = p[6]
    elif region == 'R': L = D*np.sqrt(rho); 
    elif region == 'sq43': L = .57
    if region in ('R', 'sq43'):
        if not dl < L < 1: return []
        a = dl+(L-dl)*p[5]; b = dl+(L-dl)*p[6]
    if not (0 <= a < 1 and 0 <= b < 1): return []
    return [(a, b), (b, a)]
ratio = lambda g, t, eta, rho, F, s, a, b: X(g, t, eta, rho, F, s, a, b)
rk = lambda g, *r: X(g, *r)/(1-g)
rg = lambda g, *r: X(g, *r)/g
R = [('strip rho>=tau eta^2, g<3/32, cross [1/32]', (0, .09375, 'strip', 'cross', ratio)), ('strip, square R (D=1.3) [1/32]', (0, .09375, 'strip', 'R', ratio)),
     ('near rho = tau eta^2 (both sides), g<3/32, cross [1/32]', (0, .09375, 'near', 'cross', ratio)),
     ('gap >= 1/29, g<3/32, whole square [1/32]', (0, .09375, 'gap', 'any', ratio)), ('lemma (a) slack X - bound', (0, .999, 'ge', 'any', lambda g, t, e, r, F, s, a, b: (X(g, t, e, r, F, s, a, b)-(1-g)*(r-t*e*e)-g*(1+r-e)))),
     ('lemma (b): X/gamma, g>=1/2, whole square [1/2]', (.5, .999, 'ge', 'any', rg)), ('lemma (c): X/gamma, g<1/2, min<=s [1/3]', (0, .4999, 'ge', 'lowany', rg)),
     ('rho>=tau eta^2, 3/32<=g<1/2, saddle, min<=s [1/32]', (.09375, .5, 'ge', 'low', ratio)),
     ('rho<tau eta^2, g<=0.12, cross [1/32]', (0, .12, 'lt', 'cross', ratio)), ('rho<tau eta^2, g<=0.12, square [0.43,s]^2 [1/32]', (0, .12, 'lt', 'sq43', ratio)),
     ('rho<tau eta^2, 0.12<=g<=1/2, min<=s [1/32]', (.12, .5, 'lt', 'low', ratio)), ('rho<tau eta^2, 1/2<=g<=0.95, min<=s: X/kappa [1/4]', (.5, .95, 'lt', 'low', rk)),
     ('rho<tau eta^2, 0.94<=g<=0.95: X/kappa [1/4]', (.94, .95, 'lt', 'low', rk)), ('rho<tau eta^2, 0.95<=g<=0.9999: X/kappa [1/4]', (.95, .9999, 'lt', 'low', rk))]
_pts = points
def points(region, p, dl, rho):
    if region == 'lowany': return _pts('low', p, dl, rho)
    return _pts(region, p, dl, rho)
for name, rng in R:
    f, dec = make(rng if rng[3] != 'lowany' else rng)
    if rng[3] == 'lowany':                                              # no saddle condition in lemma (c)
        f0 = f
        def f(p, dec=dec, obj=rng[4]):
            with np.errstate(all='ignore'):
                g, t, eta, rho, dl = dec(p)
                if not (0 < rho < 1 and 0 < dl < 1): return 1e3
                F, T = core(g, t, eta, rho, 1-dl, dl)
                if not F > 0: return 500+min(-F, 100)
                P = points('lowany', p, dl, rho); v = min([obj(g, t, eta, rho, F, 1-dl, a, b) for a, b in P] or [150.]); return v if np.isfinite(v) else 140.
    best = None
    for sd in range(sd0, sd0+ns):
        q = DE(f, [(0, 1)]*10, seed=sd, popsize=18, maxiter=500, tol=1e-10, init='sobol')
        if best is None or q.fun < best.fun: best = q
    g, t, eta, rho, dl = [mpf(float(v)) for v in dec(best.x)]; pts = points(rng[3], best.x, float(dl), float(rho)); s = 1-dl
    F, T = core(g, t, eta, rho, s, dl); v = min(rng[4](g, t, eta, rho, F, s, mpf(float(a)), mpf(float(b))) for a, b in pts)
    ok = F > 0 and (T >= 0 or rng[3] in ('any', 'lowany'))
    print(f'{name}: smallest found {mp.nstr(v, 8)} (float {best.fun:.8g}; saddle-type and F_R>0 at 60 digits: {ok}, T={mp.nstr(T, 3)}, F={mp.nstr(F, 3)}) at gamma,tau,eta,rho,s =', [mp.nstr(q, 8) for q in (g, t, eta, rho, s)], 'a,b =', [f'{c:.6g}' for c in pts[0]], flush=True)
