"""Claim in the text (why the old units are not enough): 'As gamma -> 0 and rho -> 0, X/(S gamma) -> 0' at points of K_x with fixed x, y < 1.
With the C term this needs gamma^2/rho -> 0 (the C term is gamma F_R s^(2k-1)(xy)^-k with F_R ~ rho^((2g-1)/2)).  Real saddle: om = 1, z chosen with T >= 0, F > 0, tau = 1/2 -> rho >= tau eta^2."""
from mpmath import mp, mpf, nstr, findroot
mp.dps = 60
src = open('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/attack/attack.py').read(); exec(src[src.index('def core'):src.index('D = 1.3')].replace(', M=np', ''))
t = mpf(1)/2; e = mpf(1); x = mpf('.5'); y = mpf('.9')
print('tau = 1/2, eta = sqrt(rho) (so rho > tau eta^2), s = 1 - sqrt(rho) z; largest T over z in (0, 1.3] decides z; point (x,y) = (0.5, 0.9), which is in K_x only if max >= s, so also (0.5, 1 - sqrt(rho)/4)')
for g_, r_ in (('1e-2', '1e-4'), ('1e-3', '1e-6'), ('1e-3', '1e-12'), ('1e-4', '1e-16'), ('1e-4', '1e-5'), ('1e-6', '1e-8')):
    g = mpf(g_); rho = mpf(r_); l = mp.sqrt(rho); eta = e*l; best = max(((core(g, t, eta, rho, 1-l*z, l*z)[1]*l**(2*(1-g)), z) for z in [mpf(i)/50 for i in range(1, 66)]), key=lambda q: q[0])
    T, z = best; s = 1-l*z; F, _ = core(g, t, eta, rho, s, l*z); hi = 1-l*z/2
    v = X(g, t, eta, rho, F, s, 1-x, 1-hi); v0 = X(g, t, eta, rho, mpf(0), s, 1-x, 1-hi)
    sq = X(g, t, eta, rho, F, s, 1-x, 1-x); sq0 = X(g, t, eta, rho, mpf(0), s, 1-x, 1-x)
    print('gamma', g_, 'rho', r_, ' saddle-type z', nstr(z, 3), 'T^', nstr(T, 3), 'F_R', nstr(F, 4), ' X/(S g) at (0.5, 0.5):', nstr(sq, 5), ' without the C term:', nstr(sq0, 5), '  at cross point (0.5, 1-lz/2):', nstr(v, 5), nstr(v0, 5))
