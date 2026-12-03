"""Exact formulas for verify_co.py (rho >= tau eta^2).  l = sqrt(rho), e = eta/l, 1-s = l z.  P = 1 - 2 gamma."""
from formulas_margin import *
def Gco(g, t, e, l, z):
    k = 1-g; s = 1-l*z; P = 1-2*g; A = s*s+2*e*s*z+z*z; B = s*s+z*z; Q = s*s+e*s*z+z*z; V = z+(e-l)*s
    Ga = A**(-1-k)*(2*k*s*(e*e-1)+P*(1-e*l)*A)-B**(-1-k)*(2*k*s-P*B)
    Gb = Q**(-1-k)*(k*s*(V*V-1)-(g-k*l*V)*Q)
    return t*Ga+(1-2*t)*Gb
def Gcov(g, t, e, dl, v):                                    # z^(2k) G, v = 1/z, l = dl v
    k = 1-g; s = 1-dl; P = 1-2*g; l = dl*v; A = s*s*v*v+2*e*s*v+1; B = s*s*v*v+1; Q = s*s*v*v+e*s*v+1; W = 1+(e-l)*s*v
    Ga = A**(-1-k)*(2*k*s*(e*e-1)*v*v+P*(1-e*l)*A)-B**(-1-k)*(2*k*s*v*v-P*B)
    return t*Ga+(1-2*t)*Q**(-1-k)*(k*s*(W*W-v*v)-(g-k*dl*W)*Q)
def Geta(g, t, eta, w, u):                                   # G^ in eta units
    k = 1-g; s = 1-eta*u; P = 1-2*g; A = w*s*s+2*s*u+u*u; B = w*s*s+u*u; Q = w*s*s+s*u+u*u; V = s*(1-eta*w)+u
    return t*(A**(-1-k)*(2*k*s*(1-w)+P*(1-eta)*A)-B**(-1-k)*(2*k*s*w-P*B))+(1-2*t)*Q**(-1-k)*(k*s*(V*V-w)-(g-k*eta*V)*Q)
def q123(case, e, x, y, r, be_):
    """scaled Q's at a cross point.  near: not used here."""
def far(case, g, t, e, a, r, z, c):
    """X/(S gamma) without the C term at the cross point with one coordinate 1-a and the other 1 - l z c, l = r a; returns value, T1, T2, H."""
    k = 1-g; l = r*a; H = a*l; X_, o = 1-a, 1-l*z*c; c1, c2, c3 = 1+l*l-2*e*l, 1+l*l-e*l, 1+l*l
    q3 = r*X_*o+z*c
    if case == '1': q2 = q3+e*o; q1 = q2+e*r*z*c*X_          # x = 1-a (low), y = o
    else: q2 = q3+e*r*z*c*X_; q1 = q2+e*o                    # y = 1-a (low), x = o
    T1 = k*(t*(1-e*e)*q1**(-1-k)+(1-2*t)*q2**(-1-k)+t*q3**(-1-k)); T2 = t*c1*q1**-k+(1-2*t)*c2*q2**-k+t*c3*q3**-k
    return H**g*T1/a**2+g*H**-k*T2, T1, T2, H
