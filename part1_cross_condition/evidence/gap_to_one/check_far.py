"""Far lemma (om + al + be >= 4, kappa <= 0.051, rho < tau eta^2, any s with C = R_tau(s) > 0):
constants in interval arithmetic, and X/(S gamma) at 60 digits by random sampling (not a proof)."""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ends_fixed_gamma'))
from mpmath import iv
import common as C
mp = C.mp; M = mp.mpf; iv.prec = 100; random.seed(4); U = lambda a, b: M(a)+(M(b)-M(a))*M(random.random())
K = iv.mpf('0.051')
print("E <= (K/4)^-K =", iv.exp(-K*iv.log(K/4)).b, " rho e_B at rho = 1/2:", ((iv.exp(K*iv.log(iv.mpf(9)/2))-1)/2).b)
print("eta <= 1/2 bracket:", ((1-K)/2 - iv.mpf('0.5')*(iv.mpf('0.25')+K/2)).a)
g = lambda r, zi: ((1-K)*(1-r-iv.mpf('0.02')) - iv.mpf('0.625')*(1-r) - iv.mpf('0.625')*zi).a
print("final bound at rho = 0.204, 1/z = 1/4:", g(iv.mpf('0.204'), iv.mpf('0.25')), " at rho = 1/2, 1/z = 0.102:", g(iv.mpf('0.5'), iv.mpf('0.102')))
n = 0; mX = M(99); bad = 0; best = None
while n < 40000:
    k = M('0.051')*(1 if random.random() < .5 else M(10)**-U(0, 6)); eta = random.choice([M(1), U(0, 1), M(10)**-U(0, 4)]); tau = random.choice([M('.5'), U(0, .5), M(10)**-U(0, 5)/2])
    rho = tau*eta*eta*random.choice([1-M(10)**-U(1, 9), U(0, 1), M(10)**-U(0, 9)]); om = rho/(k*eta*eta)
    d = random.choice([M(10)**-U(0, 12), U(0, 1), k*eta*M(10)**U(-2, 2)])
    if d >= 1: continue
    F, G = C.FG(1-k, tau, eta, rho, d)
    if F <= 0: continue
    b = random.choice([d, U(d, 1)*(1-M(10)**-9), d+(1-d)*M(10)**-U(0, 9)]); a = random.choice([M(0), U(0, 1)*(1-M(10)**-9), M(10)**-U(0, 9)])
    if om+(a+b)/(k*eta) < 4:                              # move to the boundary om + al + be = 4 if possible
        a = (4-om)*k*eta-b
        if not 0 <= a < 1: continue
    if b >= 1 or b < d or a >= 1: continue
    n += 1
    for p in ((a, b), (b, a)):
        X = C.Xab(1-k, tau, eta, rho, F, 1-d, *p)
        if X < mX: mX = X; best = [mp.nstr(z, 5) for z in (k, tau, eta, rho, d, *p)]
        bad += not X > M('0.07')
print(n, "far points (no saddle condition): X/(S gamma) <= 0.07 at", bad, "; smallest", mp.nstr(mX, 6), "at (kappa, tau, eta, rho, delta, a, b) =", best)
