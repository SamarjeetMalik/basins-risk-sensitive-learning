"""Diagnostic (NOT a certificate): can the reviewer's 9 frontier sub-boxes be closed if every k-term
is bounded at sup Q_k?  In L runs rho = l^2, eta = e l with e in [0,1], so varrho_1 = l^2(1-e^2) >= 0 and
c_1 = 1 + l^2 - 2 e l >= (1-l)^2 >= 0: all three terms a_k Q^(g-2)[(1-g) varrho + g c Q] decrease in Q.
mpmath iv for the gamma-dependence; sup Q_k from corners in floats (not outward-rounded)."""
import sys, time
from mpmath import iv, mpf
iv.dps = 30
M = 0.23
def Iv(a, b): return iv.mpf([a, b])
def supQ(case, g, t, e, l, s, w, c):
    xs = (s[0]*w[0], s[1]*w[1]); ys = (1-(1-s[0])*(1-c[0]), 1-(1-s[1])*(1-c[1]))
    if case == 'L2': xs, ys = ys, xs
    rho, eta = l[1]**2, e[1]*l[1]
    q = [0, 0, 0]
    for x in xs:
        for y in ys:
            Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
            q = [max(q[0], Q1), max(q[1], Q2), max(q[2], Q3)]
    return [v*(1+1e-12)+1e-300 for v in q], xs, ys
def lower(case, B, useC=True):
    g, t, e, l, s, w, c = B
    q, xs, ys = supQ(case, *B)
    G = Iv(*g); lo_l, lo_e = l[0], e[0]
    vr = [lo_l**2*(1-e[1]**2), lo_l**2, lo_l**2]                 # lower varrho_k
    cc = [1 + lo_l**2 - 2*e[1]*l[1], 1 + lo_l**2 - e[1]*l[1], 1 + lo_l**2]
    cc = [max(v, 0.0) for v in cc]
    f = []
    for k in range(3):
        Q = iv.mpf(q[k]); f.append((iv.exp((G-2)*iv.log(Q)) * ((1-G)*vr[k] + G*cc[k]*Q)).a)
    best = None
    for tau in (t[0], t[1]):
        v = tau*(f[0]+f[2]) + (1-2*tau)*f[1]
        best = v if best is None else min(best, v)
    Cterm = mpf(0)
    if useC:
        S = Iv(*s); rho = Iv(*l)**2; eta = Iv(*e)*Iv(*l); T = Iv(*t)
        Q3 = rho*S**2 + (1-S)**2; Q2 = Q3 + eta*(1-S)*S; Q1 = Q2 + eta*S*(1-S)
        d3 = rho*S - (1-S); d2 = d3 - eta*S; d1 = d2 + eta*(1-S)
        pw = lambda b, p: iv.exp(p*iv.log(b))
        K = -pw(S, 1-2*G) * (T*pw(Q1, G-1)*d1 + (1-2*T)*pw(Q2, G-1)*d2 + T*pw(Q3, G-1)*d3)
        Kl = max(K.a, 0)
        if Kl > 0 and g[0] > 0:
            xyhi = max(xs)*max(ys)
            Cterm = (G*Kl*iv.exp((G-1)*iv.log(iv.mpf(xyhi)))).a
    return best + Cterm - M
ROOTW = [0.47, 0.5, 1, 1, 1, 1, 1]
def run(case, B, useC, tmax):
    stack = [B]; n = 0; t0 = time.time(); worst = None
    while stack:
        if time.time() - t0 > tmax: return 'time', n, len(stack), worst
        b = stack.pop(); n += 1
        v = lower(case, b, useC)
        if v > 0: continue
        if worst is None or v < worst[0]: worst = (float(v), b)
        i = max(range(7), key=lambda j: (b[j][1]-b[j][0])/ROOTW[j])
        m = (b[i][0]+b[i][1])/2
        for h in ((b[i][0], m), (m, b[i][1])):
            nb = list(b); nb[i] = h; stack.append(nb)
        if n > 2_000_000: return 'cap', n, len(stack), worst
    return 'proved', n, 0, worst
F = {
 'L1-1': ('L1', [0.1175,0,0,0.4,0.5625,0,0], [0.235,0.25,0.5,0.5,0.625,1,1]),
 'L1-2': ('L1', [0.3525,0,0.875,0.6,0.875,0,0], [0.47,0.25,1,0.8,0.9375,0.5,1]),
 'L1-3': ('L1', [0.05875,0,0.75,0.2,0.9375,0,0], [0.1175,0.25,0.875,0.3,0.96875,0.5,1]),
 'L1-4': ('L1', [0.05875,0,0.5,0.2,0.78125,0,0], [0.1175,0.125,0.75,0.25,0.8125,0.5,1]),
 'L1-5': ('L1', [0.1175,0,0.875,0.3,0.96875,0,0], [0.235,0.125,0.9375,0.4,0.984375,0.5,1]),
 'L2-1': ('L2', [0.235,0,0,0.4,0.75,0,0], [0.47,0.25,0.5,0.6,0.875,1,1]),
 'L2-2': ('L2', [0,0,0.5,0.6,0.5625,0,0.5], [0.1175,0.5,1,0.7,0.625,1,1]),
 'L2-3': ('L2', [0.3525,0,0.5,0.3,0.625,0,0], [0.47,0.25,1,0.4,0.6875,1,1]),
 'L2-4': ('L2', [0,0,0.5,0.5,0.625,0,0.5], [0.1175,0.5,1,0.6,0.6875,1,1]),
}
name, useC = sys.argv[1], sys.argv[2] == 'C'
case, lo, hi = F[name]
r = run(case, [(a, b) for a, b in zip(lo, hi)], useC, float(sys.argv[3]))
print(name, 'withC' if useC else 'noC', r[0], 'boxes', r[1], 'open', r[2], 'worst', None if r[3] is None else (round(r[3][0], 4), r[3][1]), flush=True)
