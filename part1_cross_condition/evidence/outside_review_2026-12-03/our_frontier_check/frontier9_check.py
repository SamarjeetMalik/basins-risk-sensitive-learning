import random, sys
sys.argv = ['x', 'L1-1', 'noC', '1']
src = open('frontier9.py').read().split("name, useC = sys.argv[1]")[0]
exec(src)
random.seed(1)
def Xg_noC(case, g, t, e, l, s, w, c):
    x, y = s*w, s + (1-s)*c
    if case == 'L2': x, y = y, x
    rho, eta = l*l, e*l
    Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
    a = (t, 1-2*t, t); vr = (rho-eta**2, rho, rho); cc = (1+rho-2*eta, 1+rho-eta, 1+rho)
    return sum(a[k]*Q**(g-2)*((1-g)*vr[k] + g*cc[k]*Q) for k, Q in enumerate((Q1, Q2, Q3)))
for name, (case, lo, hi) in F.items():
    B = [(a, b) for a, b in zip(lo, hi)]
    v = lower(case, B, False); v = v.a if hasattr(v, "a") else v; lb = float(v) + M
    mn = min(Xg_noC(case, *[random.uniform(a, b) for a, b in B]) for _ in range(200000))
    print(name, 'lower bound of sum', round(lb, 4), ' smallest sampled sum', round(mn, 4), 'OK' if mn >= lb - 1e-9 else 'VIOLATION')
