import mpmath as mp, sys
mp.mp.dps = 30
from indep_lib import make
base = dict(alpha=mp.mpf('0.2'), rho=mp.mpf('0.05'), eta=mp.mpf('0.25'), tau=mp.mpf('0.1'), L=mp.mpf(0), lam=mp.mpf('2.25'))
zbar = mp.mpf('0.861009077398621'); cstar = mp.mpf('3.87527014569233')
zbar_c = None
m0, m1 = mp.mpf('0.35'), mp.mpf('0.97')
def Dfun(par, mu):
    P = dict(base); P[par] = P[par] + mu
    g, D, w1 = make(G=1+cstar, **P); return D
# refine zbar at the c-ghost exactly
D0 = Dfun('eta', 0)
zbar = mp.re(mp.findroot(lambda z: mp.diff(D0, z), zbar))
print('D0(zbar)', mp.nstr(D0(zbar),5), 'zbar', mp.nstr(zbar,15))
beta = mp.diff(D0, zbar, 2)/2
for par in sys.argv[1:]:
    a = mp.diff(lambda mu: Dfun(par, mu)(zbar), 0)
    sgn = 1 if a > 0 else -1
    kap = mp.pi/(zbar*(1-zbar)**2*mp.sqrt(abs(a)*beta))
    print(par, 'a=', mp.nstr(a,10), 'beta', mp.nstr(beta,10), 'kappa_pred', mp.nstr(kap,12))
    for e in ['1e-4','1e-6','1e-8','1e-10']:
        e = mp.mpf(e); D = Dfun(par, sgn*e)
        f = lambda z: 1/(z*(1-z)**2*D(z))
        wd = mp.sqrt(e/beta*abs(a))
        pts = sorted([m0, m1, zbar] + [zbar + s*wd*10**j for s in (-1,1) for j in range(0,8) if m0 < zbar + s*wd*10**j < m1])
        t = mp.quad(f, pts)
        print('  eps', mp.nstr(e,3), 'sqrt(eps)T', mp.nstr(mp.sqrt(e)*t,12), 'ratio', mp.nstr(mp.sqrt(e)*t/kap,10))
