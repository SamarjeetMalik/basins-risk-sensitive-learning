import math
from scipy.integrate import solve_ivp
alpha, rho, tau, L, lam = 0.2, 0.05, 0.1, 0.0, 2.25
G = 1 + 3.87527014569233; kappa = 951.486591994
w  = lambda q: math.exp(-(-math.log(q))**alpha)
w1 = lambda q: w(q)*alpha*(-math.log(q))**(alpha-1)/q
a = (tau, 1-2*tau, tau)
def run(p, eps, m1=0.97):
    eta = 0.25 - eps
    if min(p) >= m1: return 0.0
    def g(x, y):
        Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
        d3 = rho*y - (1-y); d2 = d3 - eta*y; d1 = d2 + eta*(1-y)
        return a[0]*w1(Q1)*d1 + a[1]*w1(Q2)*d2 + a[2]*w1(Q3)*d3 + y*(G-1)*rho*w1(rho*x*y)
    def f(t, th):
        p1, p2 = 1/(1+math.exp(-th[0])), 1/(1+math.exp(-th[1]))
        return [p1*(1-p1)*g(p1,p2), p2*(1-p2)*g(p2,p1)]
    ev = lambda t, th: min(th) - math.log(m1/(1-m1)); ev.terminal=True; ev.direction=1
    s = solve_ivp(f, [0,1e9], [math.log(q/(1-q)) for q in p], events=ev, rtol=1e-10, atol=1e-12, method='LSODA')
    return s.t_events[0][0]
for eps in [1e-4, 1e-6]:
    td = run((0.35,0.35), eps); best=(td,(0.35,0.35))
    xs=[0.35,0.45,0.6,0.75,0.84,0.86,0.88,0.93,0.99,0.9999]
    for i,x in enumerate(xs):
        for y in xs[i:]:
            t=run((x,y),eps)
            if t>best[0]: best=(t,(x,y))
    print(f"eta-unfolding eps={eps:g}: sqrt(eps)T_diag={math.sqrt(eps)*td:.4f} ratio={math.sqrt(eps)*td/kappa:.5f} worst {best[1]} {math.sqrt(eps)*best[0]:.4f}")
