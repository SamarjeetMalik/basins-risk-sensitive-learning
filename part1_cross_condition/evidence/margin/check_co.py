import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas_co import *
random.seed(21); U = lambda a, b: M_(a)+(M_(b)-M_(a))*M_(random.random()); er = [M_(0)]*5; n = 0; gap = M_(9); viol = 0
for i in range(8000):
    g = random.choice([U(0, '.09375'), M_(10)**-U(1, 9), U(0, '.5')]); k = 1-g; t = random.choice([U(0, .5), M_('.5'), M_(0)]); e = U(0, '3.16'); l = random.choice([U(0, '.74'), M_(10)**-U(0, 6)*M_('.74')])
    if e*l > 1: continue
    z = random.choice([U(0, '1.3'), U(0, 1/l)])
    if l*z >= 1: continue
    n += 1; f, E, s, _ = fE(g, t, e, l, z); G = (1-2*g)*l*f+s*E; G2 = Gco(g, t, e, l, z); F0, G0 = C.FG(g, t, e*l, l*l, l*z)
    er[0] = max(er[0], abs(G-G2)/(1+abs(G))); er[1] = max(er[1], abs(G0-l**(-2*k)*G2)/(1+abs(G0))); er[2] = max(er[2], abs(Gcov(g, t, e, l*z, 1/z)-z**(2*k)*G2)/(1+abs(z**(2*k)*G2)))
    if e > 0: er[3] = max(er[3], abs(Geta(g, t, e*l, 1/(e*e), z/e)-e**(2*k)*G2)/(1+abs(e**(2*k)*G2)))
    a = random.choice([U(l*z, 1), 1-M_(10)**-U(0, 9)]); c = U(0, 1)
    for cs in '12':
        A, B_ = (a, l*z*c) if cs == '1' else (l*z*c, a)
        v = C.Xab(g, t, e*l, l*l, M_(0), s, A, B_); w, T1, T2, H = far(cs, g, t, e, a, l/a, z, c); er[4] = max(er[4], abs(v-w)/(1+abs(v)))
        if T1 > 0 and T2 > 0 and H < 1:
            b = min(T1/(2*a*a), g*M_(2)**(k/g)*T2); viol += not w > b
print(n, 'points; max errors: G simple form vs (1-2g) l f + s E, vs G_R, the v form, the eta form, the far form of X:', [mp.nstr(q, 3) for q in er], '; two-case bound violated', viol)
