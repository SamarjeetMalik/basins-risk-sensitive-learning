"""Where does the saddle's stable manifold start when g(.,1) has a zero below the saddle?

Input: parameter sets from prelec_search.out with an edge zero of g(.,1) in the (E'') region.
For each: trace the branch x < s < y of the saddle's stable manifold backward (adaptive RK45 in
logit coordinates, long horizon) and report its backward end; report min X along the branch;
and integrate forward a few starts near the top edge on either side of the edge zero.
Usage: nice -n 10 python edge_end_trace.py
"""
import math, sys, os, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import Model, diag_zeros
from scipy.integrate import solve_ivp

recs = []
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prelec_search.out')):
    if line.startswith('('):
        r = ast.literal_eval(line)
        if r[-1]: recs.append(r)

lg = lambda p: math.log(p/(1-p)); ex = lambda t: 1/(1+math.exp(-t))

def make(r):
    fam, par, rho, eta, tau, G = r[:6]
    return Model(fam, par, rho, eta, tau, G=G, L=1.0, lam=2.25)

def back_trace(M, s, eps=1e-7, T=1e9):
    def f(t, th): return [-v for v in M.F(th)]
    ev = lambda t, th: min(ex(th[0]) - 1e-12, 1 - 1e-12 - ex(th[1]))
    ev.terminal = True
    sol = solve_ivp(f, (0, T), [lg(s-eps), lg(s+eps)], method='LSODA', rtol=1e-11, atol=1e-13,
                    events=ev, dense_output=False, max_step=1e4)
    P = [(ex(a), ex(b)) for a, b in zip(sol.y[0], sol.y[1])]
    return P, sol.t[-1]

def fate(M, p0, s, T=1e10):
    """classify by proven regions: max<s small-ish -> try (0,0) via Thm basins(b) needs D<0 on (0,s): yes here;
       min > s -> (1,1) via Thm basins(a) (D>0 on (s,1))."""
    if max(p0) < s: return '(0,0)', 0
    if min(p0) > s: return '(1,1)', 0
    e1 = lambda t, th: max(ex(th[0]), ex(th[1])) - s; e1.terminal = True; e1.direction = -1
    e2 = lambda t, th: s - min(ex(th[0]), ex(th[1])); e2.terminal = True; e2.direction = -1
    sol = solve_ivp(lambda t, th: M.F(th), (0, T), [lg(p0[0]), lg(p0[1])], method='LSODA', rtol=1e-10,
                    atol=1e-12, events=[e1, e2])
    if len(sol.t_events[0]): return '(0,0)', sol.t_events[0][0]
    if len(sol.t_events[1]): return '(1,1)', sol.t_events[1][0]
    return 'unresolved', sol.t[-1]

for r in recs:
    M = make(r)
    zs, pos0, pos1 = diag_zeros(M, n=4000)
    s = [z for z, p in zs if p == '-+'][-1]
    print("== %s par=%s rho=%.4f eta=%.4f tau=%.4f G=%.4f ; zeros %s ; D>0 near 0: %s near 1: %s"
          % (r[0], r[1], r[2], r[3], r[4], r[5], [(round(z, 5), p) for z, p in zs], pos0, pos1))
    print("   edge zeros of g(.,1) with D(sqrt q)<0, q<s:", [(float('%.6g' % q), t) for q, t in r[-1]])
    P, T = back_trace(M, s)
    end = P[-1]
    Xmin = min(M.X(x, y) for x, y in P[1:])
    mono = all(P[i+1][0] <= P[i][0] + 1e-15 and P[i+1][1] >= P[i][1] - 1e-15 for i in range(len(P)-1))
    print("   backward branch end: (%.6g, %.12f) after time %.3g; monotone %s; min X along branch %.4g"
          % (end[0], end[1], T, mono, Xmin))
    for q, t in r[-1]:
        for dx in (-0.5, 0.5):
            x0 = q*(1+dx) if q < 0.5 else q + dx*(s-q)*0.2
            for y0 in (1-1e-3, 1-1e-6):
                out, tt = fate(M, (x0, y0), s)
                print("     start (%.6g, 1-%.0e) %s of edge zero %.4g -> %s (t=%.3g)" %
                      (x0, 1-y0, 'left' if dx < 0 else 'right', q, out, tt))
