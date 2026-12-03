"""Exact check of the identities in the proof that sharing raises the incentive at every profile (power weighting),
plus numerical checks of each case. Needs numpy."""
import itertools, numpy as np
from fractions import Fraction as Fr
# Each identity below is polynomial, of degree at most 3 in each of x, y, rho, eta. A polynomial of degree <= 4 in each
# variable that vanishes on a 5x5x5x5 grid is identically zero, so exact rational evaluation there proves the identity.
vals = [Fr(1, 7), Fr(2, 5), Fr(3, 4), Fr(5, 3), Fr(-2, 9)]
def parts(x, y, r, e):
    Q3 = r*x*y + (1-x)*(1-y); Q2 = Q3 + e*(1-x)*y; Q1 = Q2 + e*x*(1-y)
    return Q1, Q2, Q3
for x, y, r, e in itertools.product(vals, repeat=4):
    Q1, Q2, Q3 = parts(x, y, r, e)
    d1, d2, d3 = [u - v for u, v in zip(parts(x + 1, y, r, e), (Q1, Q2, Q3))]      # exact: each Q is affine in x
    A1, A3 = 1 - y + e*y, 1 - y
    assert d1 - d2 == e*(1-y) and d3 - d2 == e*y and d1 - 2*d2 + d3 == e
    assert Q1 - x*d1 == A1 and Q2 - x*d2 == A1 and Q3 - x*d3 == A3
    assert d1*Q2*Q3 - 2*d2*Q1*Q3 + d3*Q1*Q2 == e*r*y**2*Q1 + e*(1-y)*A1*Q3
print('identities proved (exact rational evaluation on a 5^4 grid): OK')
rng = np.random.default_rng(3); N = 3_000_000
X, Y = 1/(1+np.exp(-rng.uniform(-20, 20, (2, N)))); R = rng.uniform(1e-3, .999, N); H = rng.uniform(1e-3, 1, N); nu = rng.uniform(0, 1, N)
q3 = R*X*Y + (1-X)*(1-Y); q2 = q3 + H*(1-X)*Y; q1 = q2 + H*X*(1-Y)
D3 = R*Y - (1-Y); D2 = D3 - H*Y; D1 = D2 + H*(1-Y)
E = D1*q1**-nu - 2*D2*q2**-nu + D3*q3**-nu
for name, m in [('d2>=0', D2 >= 0), ('d2<0<=d3', (D2 < 0) & (D3 >= 0)), ('d3<0', D3 < 0)]:
    print('%-9s: %7d points, min E/eta = %.4g' % (name, m.sum(), (E[m]/H[m]).min()))
m = D2 >= 0; print('in case d2>=0, min (E - eta*y*u3)/eta = %.3g' % (((E - H*Y*q3**-nu)/H)[m].min()))
