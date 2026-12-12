# Remark 10.5: full 2D flow from many starts, Prelec example with L = 0.001 (from a fresh-context AI audit, 11 Dec 2026).
import numpy as np, math
from scipy.integrate import solve_ivp
alpha, rho, eta, tau, L, lam = 0.2, 0.05, 0.25, 0.1, 0.001, 2.25
cstar = 3.89695694795301; kappa = 2720.71061463492
w  = lambda q: math.exp(-(-math.log(q))**alpha)
w1 = lambda q: w(q)*alpha*(-math.log(q))**(alpha-1)/q
a = (tau, 1-2*tau, tau)
def g(x, y, G):
    Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
    d3 = rho*y - (1-y); d2 = d3 - eta*y; d1 = d2 + eta*(1-y)
    return a[0]*w1(Q1)*d1 + a[1]*w1(Q2)*d2 + a[2]*w1(Q3)*d3 + y*((G-1)*rho*w1(rho*x*y) - lam*L*(1-rho)*w1((1-rho)*x*y))
def run(p, eps, m1=0.97):
    if min(p) >= m1: return 0.0
    G = 1 + cstar + eps
    th0 = [math.log(p[0]/(1-p[0])), math.log(p[1]/(1-p[1]))]
    def f(t, th):
        p1, p2 = 1/(1+math.exp(-th[0])), 1/(1+math.exp(-th[1]))
        return [p1*(1-p1)*g(p1,p2,G), p2*(1-p2)*g(p2,p1,G)]
    ev = lambda t, th: min(th) - math.log(m1/(1-m1)); ev.terminal=True; ev.direction=1
    s = solve_ivp(f, [0, 1e9], th0, events=ev, rtol=1e-10, atol=1e-12, method='LSODA')
    assert len(s.t_events[0]), (p, s.status)
    return s.t_events[0][0]
for eps in [1e-4, 1e-6]:
    td = run((0.35,0.35), eps); best = (td, (0.35,0.35))
    xs = [0.35, 0.4, 0.5, 0.6, 0.7, 0.8, 0.85, 0.86, 0.87, 0.9, 0.95, 0.99, 0.9999]
    for x in xs:
        for y in xs:
            if y < x: continue
            t = run((x,y), eps)
            if t > best[0]: best = (t, (x,y))
    print(f"eps={eps:g} sqrt(eps)T_diag={math.sqrt(eps)*td:.4f} ratio={math.sqrt(eps)*td/kappa:.5f}  worst grid start {best[1]} sqrt(eps)T={math.sqrt(eps)*best[0]:.4f}")
