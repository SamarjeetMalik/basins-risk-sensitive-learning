"""Units sqrt(rho): l = sqrt(rho), eta = e l, delta = l d, a = l al, b = l be.  Everything in terms of (gamma, tau, e, l, d):
F_R = l^(1-2k) f, G_R = l^(-2k) [(1-2 gamma) l f + s E], E = -df/dd, X/(S gamma) = l^(-2k) Xt."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ends_fixed_gamma'))
import common as C
mp = C.mp; M_ = mp.mpf
def fE(g, t, e, l, d):
    k = 1-g; s = 1-l*d; A = s*s+2*e*s*d+d*d; B = s*s+d*d; Q = s*s+e*s*d+d*d
    M = s*(e-l)+(1-e*l)*d; m = d-l*s; V = d+(e-l)*s; Qd = 2*V-e*s-e*l*d; c1, c2, c3 = 1+l*l-2*e*l, 1+l*l-e*l, 1+l*l
    f = t*(M*A**-k+m*B**-k)+(1-2*t)*V*Q**-k
    E = t*(2*k*M*M*A**(-1-k)-c1*A**-k-c3*B**-k+2*k*m*m*B**(-1-k))+(1-2*t)*(k*V*Qd*Q**(-1-k)-c2*Q**-k)
    return f, E, s, (c1, c2, c3)
def Xt(g, t, e, l, f, s, al, be):
    k = 1-g; x, y = 1-l*al, 1-l*be; c1, c2, c3 = 1+l*l-2*e*l, 1+l*l-e*l, 1+l*l
    q3 = x*y+al*be; q2 = q3+e*al*y; q1 = q2+e*x*be
    return (g*l*f*s**(1-2*g)*(x*y)**-k+t*(k*(1-e*e)*q1**(-1-k)+g*c1*q1**-k)+(1-2*t)*(k*q2**(-1-k)+g*c2*q2**-k)+t*(k*q3**(-1-k)+g*c3*q3**-k))
