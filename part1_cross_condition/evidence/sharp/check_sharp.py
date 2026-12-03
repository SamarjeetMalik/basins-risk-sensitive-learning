"""High-precision checks of the formulas and hand bounds for the sharper margin."""
import sys, os, random
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H_, os.path.join(H_, '..', 'margin')]
from formulas_co import *
mp.mp.dps = 50; random.seed(17); U = lambda a, b: M_(a)+(M_(b)-M_(a))*M_(random.random())
def psi(g, t, e, l, r):                                      # (1 + e r + r^2)^(1+k) phi'(r); f(p) = l^(1-2k) phi(p/l), p = (1-s)/s
    k = 1-g; P = 1-2*g; w = 1+l*r; a = 1+2*e*r+r*r; b = 1+r*r; q = 1+e*r+r*r
    na = 2*k*(e*e-1)*w+P*(1-e*l)*a; nb = 2*k*w-P*b; nq = k*(r+e-l)*(e+2*r)-q
    return -(t*((q/a)**(1+k)*na-(q/b)**(1+k)*nb)+(1-2*t)*nq)
if __name__ == '__main__':
    er = M_(0); cnt = dict(c=0, far=0, u7=0, amgm=0); bad = dict(cnt); mn = M_(9); sgn = 0
    for i in range(30000):
        g = random.choice([U(0, .5), M_(10)**-U(1, 9), M_('.5')-M_(10)**-U(1, 9)]); k = 1-g; t = random.choice([U(0, .5), M_('.5'), M_(0)]); eta = random.choice([U(0, 1), M_(1), M_(10)**-U(0, 6)])
        rho = random.choice([U(0, 1), eta**2*M_(10)**U(-1, 1), t*eta**2, (1-t)*eta*U(0, 1), (1-t)*eta])
        if not 0 < rho < 1: continue
        l = mp.sqrt(rho); e = eta/l; dl = random.choice([U(0, 1), M_(10)**-U(0, 8), rho/(1+rho)*U(0, 1)]); s = 1-dl
        if not 0 < dl < 1: continue
        F, G = C.FG(g, t, eta, rho, dl); r = dl/(s*l); q = 1+e*r+r*r
        if i % 6 == 0:                                       # G_R = -s^(2 gamma)... : R' = s^(-2g) rho^-g G_R and dp/ds = -1/s^2, so f'(p) = -s^(2-2g) G_R = l^(-2k) phi'
            lhs = -s**(2-2*g)*G; rhs = l**(-2*k)*psi(g, t, e, l, r)*q**(-1-k); er = max(er, abs(lhs-rhs)/(1+abs(lhs)))
        a, b = random.choice([U(dl, 1), dl, 1-M_(10)**-U(0, 12)]), random.choice([U(0, 1), M_(0), dl, 1-M_(10)**-U(0, 12)])
        if rho >= t*eta**2 and F > 0 and a >= dl and a < 1:
            v = min(C.Xab(g, t, eta, rho, F, s, a, b), C.Xab(g, t, eta, rho, F, s, b, a)); cnt['c'] += 1; bad['c'] += not v > g*(1+g)/3; mn = min(mn, v/(g*(1+g)/3))
        w, u = rho/eta**2, dl/eta                            # no saddle for omega <= 0.1 and u >= 7 (every F)
        w2 = M_('.1')*M_(random.random()); u2 = 7*M_(10)**U(0, 4); et = min(eta, (1-M_(10)**-9)/u2)
        cnt['u7'] += 1; bad['u7'] += not C.FG(g, t, et, w2*et**2, et*u2)[1] > 0
        z = r/(1+l*r)
        aa = U(0, 1); rr = random.choice([U(0, '.25'), M_(10)**-U(0, 9)]); l2 = rr*aa; e2 = min(e, 1/l2); z2 = U(0, 5)
        if l2*z2 < 1:
            for cs in '12':
                v, T1, T2, H = far(cs, g, t, e2, aa, rr, z2, U(0, 1))
                if T1 >= 0 and T2 >= 0: cnt['amgm'] += 1; bad['amgm'] += v < k**-k*T2**g*(T1/aa**2)**k*(1-M_(10)**-40)
    print('psi formula max error', mp.nstr(er, 3), '; tests', cnt, '; violations', bad, '; smallest X/(S gamma) / (gamma (1+gamma)/3):', mp.nstr(mn, 6))
    print('gamma (1+gamma)/3 at 0.47:', mp.nstr(M_('.47')*M_('1.47')/3, 8))
