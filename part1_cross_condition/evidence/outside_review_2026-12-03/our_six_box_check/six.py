"""Try the reviewer's 6 unresolved boxes with C*rho^gamma written without rho^gamma (it cancels exactly in eq. 5.1 x eq. 2.6)."""
import time
from mpmath import iv
iv.dps = 25
B = [([0.55,0.25,0.325,0.0,0.875,0.9375,0.9375],[0.575,0.5,0.353125,0.03125,0.8828125,1.0,0.96875],1),
     ([0.65,0.25,0.8875,0.0,0.375,0.5,0.5],[0.7,0.5,0.94375,0.125,0.4375,1.0,0.75],1),
     ([0.65,0.375,0.49375,0.0,0.9140625,0.984375,0.9375],[0.675,0.5,0.521875,0.0078125,0.91796875,1.0,0.953125],1),
     ([0.625,0.375,0.49375,0.0,0.953125,0.875,0.90625],[0.65,0.5,0.55,0.0078125,0.9609375,0.90625,0.9375],2),
     ([0.875,0.25,0.775,0.125,0.6875,0.5,0.75],[0.9,0.5,0.8875,0.25,0.75,1.0,1.0],2),
     ([0.933125,0.46875,0.23359375,0.0,0.9921875,0.9990234375,0.99853515625],[0.935,0.5,0.240625,0.00048828125,0.992431640625,0.99951171875,0.9990234375],2)]
pw = lambda b, e: iv.exp(e*iv.log(b))
def lb(lo, hi, which):
    g, t, eta, om, s, w, c = [iv.mpf([a, b]) for a, b in zip(lo, hi)]
    rho = eta*eta*om; a = (t, 1-2*t, t); x, y = (s*w, c) if which == 1 else (c, s*w)
    def Q(x, y): Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; return Q2 + eta*x*(1-y), Q2, Q3
    d3 = rho*s - (1-s); d2 = d3 - eta*s; d1 = d2 + eta*(1-s)
    K = -pw(s, 1-2*g)*sum(ak*pw(q, g-1)*d for ak, q, d in zip(a, Q(s, s), (d1, d2, d3)))   # = C rho^gamma
    if K.b <= 0: return 1.0
    K = iv.mpf([max(K.a, 0), K.b])
    v = K*g*pw(x*y, g-1) + sum(ak*pw(q, g-2)*((1-g)*r + g*cc*q) for ak, q, r, cc in zip(a, Q(x, y), (rho-eta*eta, rho, rho), (1+rho-2*eta, 1+rho-eta, 1+rho))) - (1-g)/4
    return float(v.a)
def prove(lo, hi, which, d=0, maxd=40):
    if lb(lo, hi, which) > 0: return 1, 0
    if d >= maxd: return 0, 1
    best = None
    for j in range(7):          # smear-like: split each coordinate, keep the split whose worse child is best
        m = (lo[j] + hi[j])/2; h1 = hi[:]; h1[j] = m; l2 = lo[:]; l2[j] = m
        sc = min(lb(lo, h1, which), lb(l2, hi, which))
        if best is None or sc > best[0]: best = (sc, j)
    j = best[1]; m = (lo[j] + hi[j])/2; h1 = hi[:]; h1[j] = m; l2 = lo[:]; l2[j] = m
    a1, b1 = prove(lo, h1, which, d+1, maxd); a2, b2 = prove(l2, hi, which, d+1, maxd); return a1+a2, b1+b2
for k, (lo, hi, wh) in enumerate(B, 1):
    t0 = time.time(); print(k, 'start lb %.3g' % lb(lo, hi, wh), 'leaves proved/unresolved', prove(lo[:], hi[:], wh), '%.0fs' % (time.time()-t0), flush=True)
