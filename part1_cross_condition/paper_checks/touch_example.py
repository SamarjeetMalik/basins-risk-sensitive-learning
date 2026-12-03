"""Numerical example (NOT a proof) for the theorem on a touch point at the lowest zero: gamma=1/4, rho=0.28, eta=1, tau=1/2.
The trap and the saddle above it merge at sigma, where R_tau has a local maximum C*.  Cooperativity fails near (1,1).
50-digit arithmetic; formulas from eq. (2.1), (2.6) and (5.1) of the paper.  Grid scans can miss narrow features."""
from mpmath import mp, mpf, diff, findroot
mp.dps = 50
g, r, e, t = mpf(1)/4, mpf('0.28'), mpf(1), mpf(1)/2; k = 1 - g
a = (t, 1 - 2*t, t); c = (1 + r - 2*e, 1 + r - e, 1 + r); v = (r - e*e, r, r)
def Q(x, y): q3 = r*x*y + (1 - x)*(1 - y); q2 = q3 + e*(1 - x)*y; return q2 + e*x*(1 - y), q2, q3
def R(z):
    d3 = r*z - (1 - z); d2 = d3 - e*z; d = (d2 + e*(1 - z), d2, d3)
    return -z**(1 - 2*g)/r**g*sum(A*q**-k*D for A, q, D in zip(a, Q(z, z), d))
def X(C, x, y): return C*g*r**g*(x*y)**-k + sum(A*q**(g - 2)*(k*w + g*C1*q) for A, q, w, C1 in zip(a, Q(x, y), v, c))      # X/gamma
s = findroot(lambda z: diff(R, z), mpf('0.5724')); C = R(s); n = 4000
print('rho < tau eta^2:', r < t*e*e, '| sigma', mp.nstr(s, 8), '| C*', mp.nstr(C, 9), "| R''(sigma)", mp.nstr(diff(R, s, 2), 5))
G = [mpf(i)/n for i in range(1, n)]; S = [C - R(z) for z in G]
print('C* - R > 0 at every grid point below sigma:', all(d > 0 for z, d in zip(G, S) if z < s - mpf(1)/n))
ch = [(G[i], G[i + 1]) for i in range(len(G) - 1) if G[i] > s + mpf(1)/n and S[i]*S[i + 1] < 0]
z1 = findroot(lambda z: C - R(z), ch[0], solver='anderson') if ch else None
print('sign changes above sigma:', len(ch), '| zero', mp.nstr(z1, 8), '| D > 0 just above sigma:', C - R(s + mpf('1e-3')) > 0, '| D < 0 above that zero:', all(d < 0 for z, d in zip(G, S) if z > z1 + mpf(1)/n))
print('X/gamma at (1,1)', mp.nstr(X(C, mpf(1), mpf(1)), 6), '| at (0.999,0.999)', mp.nstr(X(C, mpf('.999'), mpf('.999')), 6))
m = 200; P = [mpf(i)/m for i in range(1, m + 1)] + [s]
print('smallest X/gamma on a grid of {min <= sigma}, with edges:', mp.nstr(min(X(C, x, y) for x in P for y in P if min(x, y) <= s), 6))
J = lambda x, y: C*(r*x*y)**g + sum(A*q**g for A, q in zip(a, Q(x, y)))
print('check: X at (0.6,0.8) from J and from the formula:', mp.nstr(diff(J, (mpf('.6'), mpf('.8')), (1, 1))/g, 12), mp.nstr(X(C, mpf('.6'), mpf('.8')), 12))
