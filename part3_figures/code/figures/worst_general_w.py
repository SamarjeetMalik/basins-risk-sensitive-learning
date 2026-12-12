# Remark 10.5 (Theorem 10.3 for other weighting functions): Prelec diagonal passage time vs kappa*.
# Usage: python worst_general_w.py 0.001   (L; written in a fresh-context AI audit, 11 Dec 2026)
# Independent implementation from paper eqs (2.1),(2.2),(2.4); S=1. Not using model.py.
import mpmath as mp, sys
mp.mp.dps = 30
def make(alpha, rho, eta, tau, G, L, lam):
    S = 1
    w  = lambda q: mp.exp(-(-mp.log(q))**alpha)
    w1 = lambda q: w(q)*alpha*(-mp.log(q))**(alpha-1)/q
    a = (tau, 1-2*tau, tau)
    def g(x, y):
        Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
        d3 = rho*y - (1-y); d2 = d3 - eta*y; d1 = d2 + eta*(1-y)
        Vx = a[0]*w1(Q1)*d1 + a[1]*w1(Q2)*d2 + a[2]*w1(Q3)*d3
        s = x*y
        rp = ((G-S)*rho*w1(rho*s) - lam*L*(1-rho)*w1((1-rho)*s))/S
        return Vx + y*rp
    D = lambda z: z*g(z, z)
    return g, D, w1
P = dict(alpha=mp.mpf('0.2'), rho=mp.mpf('0.05'), eta=mp.mpf('0.25'), tau=mp.mpf('0.1'), L=mp.mpf(sys.argv[1]) if len(sys.argv)>1 else 0, lam=mp.mpf('2.25'))
m0, m1 = mp.mpf('0.35'), mp.mpf('0.97')
# c = G-1 free; D_c = D_{c=0} + c*Gam
g0, D0c, w1 = make(G=1, **P)
Gam = lambda z: P['rho']*z*z*w1(P['rho']*z*z)
R = lambda z: -D0c(z)/Gam(z)
# locate max of R on [m0,1) by grid then refine
zs = [m0 + (1-m0)*k/4000 for k in range(1,4000)]
vals = [R(z) for z in zs]
k = max(range(len(vals)), key=lambda i: vals[i]); print('grid argmax', zs[k], vals[k])
zbar = mp.re(mp.findroot(lambda z: mp.diff(R, z), zs[k])); cstar=None
cstar = mp.re(R(zbar)); b = mp.re(-mp.diff(R, zbar, 2)/2)
kappa = mp.pi/(zbar*(1-zbar)**2*Gam(zbar)*mp.sqrt(b))
print('L=',P['L'],'zbar',mp.nstr(zbar,15),'c*',mp.nstr(cstar,15),'b',mp.nstr(b,15),'Gam',mp.nstr(Gam(zbar),15),'kappa*',mp.nstr(kappa,15))
# second-highest R away from zbar and endpoint behaviour
far = [v for z,v in zip(zs,vals) if abs(z-zbar)>0.02]
print('max R with |z-zbar|>0.02:', mp.nstr(max(far),12), ' R near 1:', mp.nstr(R(mp.mpf('0.99999')),12))
# diagonal passage: dt = dm / (m(1-m)^2 D_eps(m)), D_eps = D0c + (c*+eps) Gam
def T(eps):
    f = lambda z: 1/(z*(1-z)**2*(D0c(z) + (cstar+eps)*Gam(z)))
    wd = mp.sqrt(eps/b)
    pts = sorted(set([m0, m1, zbar] + [zbar + s*wd*10**j for s in (-1,1) for j in range(0,8) if m0 < zbar + s*wd*10**j < m1]))
    return mp.quad(f, pts)
for e in ['1e-4','1e-6','1e-8','1e-10','1e-12']:
    e = mp.mpf(e); t = T(e); print(mp.nstr(e,3), mp.nstr(mp.sqrt(e)*t, 12), mp.nstr(mp.sqrt(e)*t/kappa, 12))
