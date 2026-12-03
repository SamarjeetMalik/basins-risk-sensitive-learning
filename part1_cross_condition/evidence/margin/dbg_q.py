import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, verify_co as L
from formulas_co import far, Gco, M_, mp
rng = np.random.default_rng(1)
lo0 = np.array([q[0] for q in L.ROOT['Q1']], float); hi0 = np.array([q[1] for q in L.ROOT['Q1']], float)
# small boxes around random points of the open hull
def show(pt, w):
    lo = np.maximum(pt-w, lo0)[None]; hi = np.minimum(pt+w, hi0)[None]; c, G, X = L.evaluate('Q1', lo, hi); g,t,e,a,r,z,cc = map(M_, map(float, pt)); v, T1, T2, H = far('1', g, t, e, a, r, z, cc)
    print('pt', np.round(pt, 5), 'w', w, 'code', c, 'G %.3g X-M bound %.3g' % (G[0], X[0]), '| exact X', mp.nstr(v, 5), 'T1', mp.nstr(T1, 4), 'T2', mp.nstr(T2, 4), 'H', mp.nstr(H, 3), 'G', mp.nstr(Gco(g, t, e, r*a, z), 4))
for pt in ([.05, .25, .05, .5, .1, .5, .5], [.05, .25, .01, .5, .01, .5, .01], [.05, .25, .001, .01, .001, .01, .01], [.001, .25, .001, .9, .001, .01, .01],[.09, .25, .001, .9, .0001, .01, .001],[.09,.25,.001,.99,.1,.01,.001]):
    for w in (1e-2, 1e-4, 1e-6): show(np.array(pt), w)
best = 9
for i in range(40000):
    pt = lo0+(hi0-lo0)*rng.random(7)*np.where(rng.random(7) < .4, 10**(-4*rng.random(7)), 1); g,t,e,a,r,z,cc = map(float, pt); l = r*a
    if t*e*e > 1 or e*l > 1 or l > .74 or l*l*(1-t*e*e) > .0345 or l*z >= 1: continue
    import math
    k=1-g;H=a*l;x,o=1-a,1-l*z*cc;q3=r*x*o+z*cc;q2=q3+e*o;q1=q2+e*r*z*cc*x
    if min(q3,H)<=0: continue
    s=1-l*z;
    if float(Gco(*map(M_,(g,t,e,l,z))))>0: continue
    T1=k*(t*(1-e*e)*q1**(-1-k)+(1-2*t)*q2**(-1-k)+t*q3**(-1-k));T2=t*(1+l*l-2*e*l)*q1**-k+(1-2*t)*(1+l*l-e*l)*q2**-k+t*(1+l*l)*q3**-k
    b=min(T1/(2*a*a), g*2**min(k/g,900)*T2); d=H**g*T1/a**2+g*H**-k*T2
    if max(b,d)<best: best=max(b,d); print('lowest of max(two-case, exact)', best, 'two-case', b, pt)
