"""Smallest xi/kappa = X/(S gamma) (kappa eta^2)^kappa / kappa found at saddles (g <= 0 < f), tau = 1/2, eta = 1, (al, be) = (0, u) or (u, 0):
for each kappa and sigma = om/kappa, u is put on the fold g = 0 by bisection (60 digits).  Upper bounds on the minimum, not proofs."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas import *
from fractions import Fraction
print("double(0.051) - 0.051 =", float(Fraction(0.051) - Fraction(51, 1000)), "; 1 - double(0.95) =", float(1 - Fraction(0.95)))
for k in ('0.05', '0.03', '0.015', '1e-3', '1e-4', '1e-6', '1e-9'):
    k = M(k)
    def val(sig, eta=M(1)):
        om = k*sig; lo, hi = M('.2'), M(3); t = M('.5')
        for _ in range(120):
            m = (lo+hi)/2
            if fgx(k, t, eta, om, m, M(0), m)[1] > 0: lo = m
            else: hi = m
        f, g, xi = fgx(k, t, eta, om, hi, M(0), hi); x2 = fgx(k, t, eta, om, hi, hi, M(0))[2]
        return min(xi, x2)/k, hi, g
    a, b = M('.05'), M(20); r = (mp.sqrt(5)-1)/2
    for _ in range(70):
        c, d = b-r*(b-a), a+r*(b-a)
        if val(c)[0] < val(d)[0]: b = d
        else: a = c
    v = val((a+b)/2); print("kappa", mp.nstr(k, 3), "xi/kappa", mp.nstr(v[0], 8), "sigma", mp.nstr((a+b)/2, 6), "u", mp.nstr(v[1], 8), " eta=0.99:", mp.nstr(val((a+b)/2, M('.99'))[0], 6))
