"""Targeted searches (float, best points recomputed at 60 digits).  1. fixed gamma >= 1/2, kappa units;  2. C -> 0+ limit at gamma = 0.12;  3. far region Q;  4. hand inequalities;  5. real multi-saddle configurations, K_x built from the actual saddles."""
import numpy as np, sys
from scipy.optimize import differential_evolution as DE
from mpmath import mp, mpf, nstr
mp.dps = 60; seed = int(sys.argv[1])
src = open('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/attack/attack.py').read(); exec(src[src.index('def core'):src.index('D = 1.3')].replace(', M=np', ''))
np.seterr(all='ignore')
def run(f, n, it=700, pop=20, k=3):
    b = None
    for i in range(k):
        q = DE(f, [(0, 1)]*n, seed=seed+i, popsize=pop, maxiter=it, tol=1e-13, init='sobol')
        if b is None or q.fun < b.fun: b = q
    return b
print('1. rho < tau eta^2, min(x,y) <= s, fixed gamma: smallest X/(S gamma) and over kappa')
for g in (.5, .55, .6, .7, .8, .9, .95, .96, .99, .999):
    k = 1-g
    def dec(p): t = .5*(1-p[0]**2); e = 1-p[1]**2*.95; r = t*e*e*10**(-6*p[2])*(1-1e-13); dl = min(k*e*10**(2.5*p[3]-1.2), 1-1e-9); s = 1-dl; a = dl+s*p[4]**3; b = p[5]**3; return t, e, r, dl, s, a, b
    def f(p):
        t, e, r, dl, s, a, b = dec(p); F, T = core(g, t, e, r, s, dl)
        if not F > 0: return 500+min(-F, 9)
        if not T >= 0: return 200+min(-T, 100)
        v = min(X(g, t, e, r, F, s, a, b), X(g, t, e, r, F, s, b, a)); return v if np.isfinite(v) else 150
    q = run(f, 6); t, e, r, dl, s, a, b = [mpf(float(z)) for z in dec(q.x)]; s = 1-dl; a = max(a, dl); G = mpf(g); F, T = core(G, t, e, r, s, dl); v = min(X(G, t, e, r, F, s, a, b), X(G, t, e, r, F, s, b, a))
    print('  gamma', g, 'X/(Sg)', nstr(v, 8), 'over kappa', nstr(v/(1-G), 6), 'F>0,T>=0:', F > 0 and T >= 0, 'tau,eta,rho,s', [nstr(z, 7) for z in (t, e, r, s)], 'a,b', nstr(a, 5), nstr(b, 5), flush=True)
print('2. rho < tau eta^2, 0.12 <= gamma <= 1/2, F_R = exp(-c), low points')
def dec2(p): g = .12+.38*p[0]**4; t = .5*(1-p[1]**3); e = 1-p[2]**3*.9; r = t*e*e*(1-.2*p[3]); dl = .02+.3*p[4]; return g, t, e, r, dl, 10**(-6*p[5]), 10**(-6*p[6])
def f(p):
    g, t, e, r, dl, x, y = dec2(p); s = 1-dl; x *= s; F, T = core(g, t, e, r, s, dl)
    if not F > 0: return 500+min(-F, 9)
    if not T >= 0: return 200+min(-T, 100)
    return min(X(g, t, e, r, F, s, 1-x, 1-y), X(g, t, e, r, F, s, 1-y, 1-x))
q = run(f, 7, 1500, 30, 4); g, t, e, r, dl, x, y = [mpf(float(z)) for z in dec2(q.x)]; s = 1-dl; x *= s; F, T = core(g, t, e, r, s, dl)
print('  smallest', nstr(min(X(g, t, e, r, F, s, 1-x, 1-y), X(g, t, e, r, F, s, 1-y, 1-x)), 8), 'F>0,T>=0:', F > 0 and T >= 0, 'gamma,tau,eta,rho,s', [nstr(z, 7) for z in (g, t, e, r, s)], 'x,y', nstr(x, 4), nstr(y, 4), 'F_R', nstr(F, 3), '(exact limit at gamma=0.12: 0.0428582)', flush=True)
print('3. strip, far region Q (low coordinate <= 1-4l), without / with the C term')
for wC in (0, 1):
    def dec3(p): g = .09375*(p[0] if p[6] < .5 else 10**(-8*p[0])); t = .5*(1-p[1]) if p[7] < .6 else .5*p[1]**4; e = 3.1623*p[2]; e = min(e, 1/np.sqrt(max(t, 1e-12))); l = .25*10**(-7*p[3]**2); z = 1.3*p[4]; a = 4*l+(1-4*l)*(1-p[5]**2 if p[8] < .5 else 10**(-6*p[5])); return g, t, e, l, z, a, p[9]
    def f(p):
        g, t, e, l, z, a, c = dec3(p); eta = e*l
        if eta > 1 or l*l*(1-t*e*e) > 1/29 or a >= 1 or a < 4*l: return 1e3
        F, T = core(g, t, eta, l*l, 1-l*z, l*z)
        if not F > 0: return 500+min(-F, 9)
        if not T >= 0: return 200+min(-T*l**(2*(1-g)), 100)
        v = min(X(g, t, eta, l*l, F*wC, 1-l*z, a, l*z*c), X(g, t, eta, l*l, F*wC, 1-l*z, l*z*c, a)); return v if np.isfinite(v) else 150
    q = run(f, 10, 700, 15, 3); print('  C term' if wC else '  no C term', 'smallest', round(float(q.fun), 6), 'gamma,tau,e,l,z,a,c', [float(f'{z:.5g}') for z in dec3(q.x)], flush=True)
print('4. hand inequalities: smallest slack (must be >= 0 up to rounding), then exact check on random points at 60 digits')
rng = np.random.default_rng(seed); n = 4000000; U = lambda a, b: a+(b-a)*rng.random(n)
g = np.where(rng.random(n) < .3, .5, np.where(rng.random(n) < .5, rng.random(n), 10**U(-6, 0))); g = np.clip(g, 1e-9, 1-1e-9); k = 1-g; t = np.where(rng.random(n) < .4, .5, np.where(rng.random(n) < .2, 0, .5*rng.random(n))); e = np.where(rng.random(n) < .3, 1., np.where(rng.random(n) < .5, rng.random(n), 10**U(-5, 0)))
r0 = t*e*e; r1 = (1-t)*e; w = np.where(rng.random(n) < .2, 0, np.where(rng.random(n) < .2, 1, rng.random(n)**3)); r = np.clip(r0+(r1-r0)*w, 1e-14, 1-1e-12); d = np.where(rng.random(n) < .5, rng.random(n), 10**U(-8, 0)); s = 1-d; F, T = core(g, t, e, r, s, d); L = (1-t)*e-r
ok = (F > 0) & (r >= r0) & (L >= 0); print('  eq:FRlow: ', int(ok.sum()), 'points with F_R>0, min relative slack', float(((F-(L-d*np.maximum(k-.5, 0)))/(1+np.abs(F)))[ok].min()), '; delta>=rho s:', float(((F-L)/(1+np.abs(F)))[ok & (d >= r*s)].min()))
bad = (~(F > 0)) & (r >= r0) & (L >= 0) & (F < L-d*np.maximum(k-.5, 0)-1e-9); print('  eq:FRlow without F_R>0: violated at', int(bad.sum()), 'points, smallest kappa there', float(k[bad].min()) if bad.any() else None)
a, b = rng.random(n), rng.random(n)**3; a = np.where(rng.random(n) < .4, 10**U(-9, 0), a); x1 = X(g, t, e, r, np.maximum(F, 0), s, a, b); m = (r >= r0) & (F > 0)
print('  (a): min relative slack', float(((x1-k*(r-r0)-g*(1+r-e))/(1+np.abs(x1)))[m].min()), ' (b): min X/gamma', float((x1/g)[m & (g >= .5)].min()), ' (c): min X/gamma', float((x1/g)[m & (g < .5) & (np.maximum(a, b) >= d)].min()))
rr = np.minimum(r0*rng.random(n)**2, 1-1e-12); rr = np.maximum(rr, 1e-300); x2 = X(g, t, e, rr, 0*F, s, a, b); rhs = g*(1-e)-k*t*e/np.maximum(a, b); m = (rhs >= 0) & (t > 0) & (rr < r0); print('  eq:farmargin (C term dropped):', int(m.sum()), 'points, min slack', float(((x2-rhs)/(1+np.abs(x2)))[m].min()))
gg = .09375*rng.random(n); gg = np.where(rng.random(n) < .5, 10**U(-4, np.log10(.09375)), gg); kk = 1-gg; T1 = 10**U(-3, 3); T2 = 10**U(-3, 3); A_ = 10**U(-3, 0); H = np.where(rng.random(n) < .5, 10**(-rng.random(n)*300), rng.random(n))
lhs = H**gg*T1/A_**2+gg*H**-kk*T2; rh = np.minimum(T1/(2*A_**2), np.exp(np.minimum(np.log(gg)+kk/gg*np.log(2)+np.log(T2), 690))); am = np.exp(gg*np.log(T2)+kk*np.log(T1/A_**2)-kk*np.log(kk)); print('  eq:twocase: min ratio', float((lhs/rh).min()), ' AM-GM bound: min ratio', float((lhs/am).min()))
print('5. real configurations with several saddles (C between a local max and min of R_tau in p); K_x from the real s_1, s_k')
cnt = [0, 0]; best = {}; nc = 0
p = np.concatenate([np.exp(np.linspace(-12, 12, 1500))])
def fp(g, t, e, r, p): k = 1-g; return t*(((e-r)+(1-e)*p)*(r+2*e*p+p*p)**-k+(p-r)*(r+p*p)**-k)+(1-2*t)*(p+e-r)*(r+e*p+p*p)**-k
for i in range(25000):
    u = rng.random(8); g = [.5+.5*u[0], .5*u[0], .09375*u[0]][i % 3]; t = .5 if u[1] < .4 else .5*u[2]; e = 1. if u[3] < .3 else 10**(-3*u[3]); r = t*e*e*(1+10**(-6*u[5])*(1 if u[6] < .5 else -1)) if u[7] < .5 else t*e*e*10**(-5*u[5]); r = float(np.clip(r, 1e-12, .999))
    v = fp(g, t, e, r, p); dv = np.diff(v); S = np.sign(dv); ch = np.where(S[:-1]*S[1:] < 0)[0]+1
    if not len(ch): continue
    lv = np.sort(v[ch]); Cs = [c for c in np.concatenate([.5*(lv[1:]+lv[:-1]), lv+1e-9, lv-1e-9]) if c > 0]
    for c in Cs:
        j = np.where((v[:-1]-c)*(v[1:]-c) < 0)[0]; sad = [z for z in j if v[z+1] > v[z]]                # f increasing in p <=> R_tau decreasing in s
        if not sad: continue
        nc += 1; ss = [1/(1+np.sqrt(p[z]*p[z+1])) for z in sad]; s1, sk = min(ss), max(ss); cnt[len(sad) > 1] += 1
        m_ = 300; hi = np.where(rng.random(m_) < .3, 1., s1+(1-s1)*rng.random(m_)); lo = sk*np.where(rng.random(m_) < .5, rng.random(m_), 10**(-6*rng.random(m_))); hi[:20] = s1; lo[:20] = np.linspace(.01, 1, 20)*sk; lo[20:40] = sk; hi[20:40] = np.linspace(s1, 1, 20)
        xx, yy = hi, lo; ks = 1-g
        def XC(x, y): # X with the C term gamma C rho^g (xy)^-k, C rho^g = c
            return g*c*(x*y)**-ks+X(g, t, e, r, 0., .5, 1-x, 1-y)
        w = np.minimum(XC(xx, yy), XC(yy, xx)).min(); need = 1/32 if g < .5 else ks/4; key = ('g<3/32' if g < .09375 else 'g<1/2' if g < .5 else 'g>=1/2')+(' rho>=tau eta^2' if r >= t*e*e else ' rho<tau eta^2')+(' several saddles' if len(sad) > 1 else '')
        if w/need < best.get(key, (9e9,))[0]: best[key] = (float(w/need), float(w), g, t, e, r, c, s1, sk)
print('  configurations', nc, 'with one / several saddles', cnt)
for k_, v_ in sorted(best.items()): print('  ', k_, 'smallest X/(Sg) / required margin %.5g (value %.5g)' % v_[:2], 'gamma,tau,eta,rho,C rho^g,s1,sk', [float(f'{z:.6g}') for z in v_[2:]])
