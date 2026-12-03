"""X(x,y) and X(y,x) can have opposite signs (example in reduction_note.tex).  50 digits, from the closed form and from J.  Numerical, not a proof.
Run: python -I -B check_x_order.py"""
from mpmath import mp, mpf, diff
mp.dps = 50
g, r, e, t, C = mpf('.28'), mpf('.04'), mpf(1), mpf('.23'), mpf('.1'); w = (t, 1 - 2*t, t)
def Q(x, y): q3 = r*x*y + (1-x)*(1-y); q2 = q3 + e*(1-x)*y; return q2 + e*x*(1-y), q2, q3
J = lambda x, y: C*(r*x*y)**g + sum(a*q**g for a, q in zip(w, Q(x, y)))
def X(x, y): return C*g*g*r**g*(x*y)**(g-1) + g*sum(a*q**(g-2)*((1-g)*v + g*c*q) for a, q, v, c in zip(w, Q(x, y), (r-e*e, r, r), (1+r-2*e, 1+r-e, 1+r)))
ok = True
for x, y in ((mpf('.95'), mpf('.90')), (mpf('.90'), mpf('.95'))):
    a, b = X(x, y), diff(J, (x, y), (1, 1)); ok &= abs(a-b) < mpf(10)**-12; print('X(%s, %s) = %s  (from J: %s)' % (x, y, mp.nstr(a, 12), mp.nstr(b, 12)))
assert ok and X(mpf('.95'), mpf('.90')) > 0 > X(mpf('.90'), mpf('.95')); print('opposite signs, and both methods agree')
