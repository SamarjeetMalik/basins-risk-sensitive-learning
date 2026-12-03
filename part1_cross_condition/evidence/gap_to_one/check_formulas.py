import random
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas import *
random.seed(3)
U = lambda a, b: M(a)+(M(b)-M(a))*M(random.random())
err = M(0); bad = 0; n = 0; tight = M(9)
best = {}
for i in range(20000):
    k = M('0.0151')*random.choice([M(1), M(10)**(-U(0, 8))]); eta = random.choice([M(1), U(0, 1), M(10)**(-U(0, 6))]); tau = random.choice([M('.5'), U(0, .5), M('.5')-M(10)**(-U(1, 8))])
    om = random.choice([U(0, 2), k*M(10)**U(-3, 3), M(10)**(-U(0, 12))]); om = min(om, M('1.7'))
    u = U(.25, 1.9) if om <= .25 else M(10)**(-U(0, 6))*M('1.9')
    if om+u > 2: continue
    mx = u if random.random() < .5 else U(u, 2-om); mx = min(mx, 2-om); mn = random.choice([M(0), U(0, 1)*min(mx, 2-om-mx), M(10)**(-U(0, 10))*min(mx, 2-om-mx)])
    al, be = (mx, mn) if random.random() < .5 else (mn, mx)
    f, g, xi = fgx(k, tau, eta, om, u, al, be); n += 1
    if i % 10 == 0:                                        # against the independent formulas of common.py
        sc = (k*eta*eta)**-k; rho = k*eta*eta*om
        F, G = C.FG(1-k, tau, eta, rho, k*eta*u); X = C.Xab(1-k, tau, eta, rho, F, 1-k*eta*u, k*eta*al, k*eta*be)
        err = max(err, abs(F/(eta*sc*f)-1), abs(G-sc*g)/(1+abs(G)), abs(X-sc*xi)/(1+abs(X)))
    a, b = lower_parts(k, eta, om, u, al+be, al*be)
    W = xi+g; w0 = W0(tau, om, u, al+be); sl = (W-w0)/k-(tau*a+(1-2*tau)*b)
    tight = min(tight, sl)
    if sl < -M(10)**-25: bad += 1
    if g <= 0: best['W/k on g<=0'] = min(best.get('W/k on g<=0', (M(99),)), (W/k, k, tau, eta, om/k, u, al, be)); best['xi/k'] = min(best.get('xi/k', (M(99),)), (xi/k, k, tau, eta, om/k, u, al, be))
print(n, "points; max relative error of fgx against common.py", mp.nstr(err, 3), "; lower-bound violations", bad, "smallest slack", mp.nstr(tight, 3))
for k_, v in best.items(): print(k_, [mp.nstr(z, 6) for z in v])
