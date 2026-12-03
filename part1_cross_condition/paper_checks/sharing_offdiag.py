"""Does sharing raise the incentive to play A away from the diagonal?  d(incentive)/d(tau)/S = dPhi_i/dp_i, power weighting.
Random search, then a 50-digit recomputation of the worst point from Phi itself (numerical differentiation)."""
import numpy as np, mpmath as mp
rng = np.random.default_rng(1)
def dPhi(x, y, g, r, e):
    Q3 = r*x*y + (1-x)*(1-y); Q2 = Q3 + e*(1-x)*y; Q1 = Q2 + e*x*(1-y)
    d3 = r*y - (1-y); d2 = d3 - e*y; d1 = d2 + e*(1-y)
    return g*(d1*Q1**(g-1) - 2*d2*Q2**(g-1) + d3*Q3**(g-1))
N = 4_000_000
x, y = 1/(1+np.exp(-rng.uniform(-9, 9, (2, N)))); g = rng.uniform(.01, .99, N); r = rng.uniform(.01, .99, N); e = rng.uniform(.05, 1, N)
v = dPhi(x, y, g, r, e)/(g*e)
print('draws %d, negative %d (%.3f%%), min of dPhi/(gamma*eta) = %.4g' % (N, (v < 0).sum(), 100*(v < 0).mean(), v.min()))
for name, m in [('x<y', x < y), ('x>y', x > y)]: print('  ', name, 'negative share %.3f%%' % (100*(v[m] < 0).mean()))
bad = np.where((v < -1e-2) & (x > .05) & (x < .95) & (y > .05) & (y < .95) & (g > .2) & (r > .1))[0]
print('   negative by more than 0.01 with moderate parameters:', len(bad))
pts = [(.25, .5, 1., .8, .2), (.25, .5, 1., .2, .8), (.25, .5, .5, .9, .1)]
if len(bad): i = bad[np.argmin(v[bad])]; pts.append(tuple(float(q[i]) for q in (g, r, e, x, y)))
mp.mp.dps = 50
for (gg, rr, ee, xx, yy) in pts:
    gg, rr, ee, xx, yy = map(mp.mpf, (gg, rr, ee, xx, yy))
    def Phi(p):
        Q3 = rr*p*yy+(1-p)*(1-yy); Q2 = Q3+ee*(1-p)*yy; Q1 = Q2+ee*p*(1-yy); return Q1**gg-2*Q2**gg+Q3**gg
    print('   gamma=%s rho=%s eta=%s at (x,y)=(%s,%s): dPhi/dp_i = %s' % tuple(mp.nstr(t, 6) for t in (gg, rr, ee, xx, yy, mp.diff(Phi, xx))))
