# Independent implementation from paper eqs (2.1),(2.2),(2.4); S=1. Not using model.py.
import mpmath as mp, sys
mp.mp.dps = 30
def make(alpha, rho, eta, tau, G, L, lam):
    S = 1
    w  = lambda q: mp.exp(-(-mp.log(q))**alpha)
    w1 = lambda q: w(q)*alpha*(-mp.log(q))**(alpha-1)/q
    a = (tau, 1-2*tau, tau)
    def g(x, y):
        Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
        d3 = rho*y - (1-y); d2 = d3 - eta*y; d1 = d2 + eta*(1-y)
        Vx = a[0]*w1(Q1)*d1 + a[1]*w1(Q2)*d2 + a[2]*w1(Q3)*d3
        s = x*y
        rp = ((G-S)*rho*w1(rho*s) - lam*L*(1-rho)*w1((1-rho)*s))/S
        return Vx + y*rp
    D = lambda z: z*g(z, z)
    return g, D, w1
