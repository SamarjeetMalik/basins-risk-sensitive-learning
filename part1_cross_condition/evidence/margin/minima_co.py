"""Float search (upper bounds on the true minima, not proofs): smallest X/(S gamma), C term dropped, on the parts R, P, Q of verify_co where G <= 0 (and F > 0)."""
import numpy as np, sys
from scipy.optimize import differential_evolution as DE
def Gf(g, t, e, l, z):
    k=1-g;s=1-l*z;P=1-2*g;A=s*s+2*e*s*z+z*z;B=s*s+z*z;Q=s*s+e*s*z+z*z;V=z+(e-l)*s
    G=t*(A**(-1-k)*(2*k*s*(e*e-1)+P*(1-e*l)*A)-B**(-1-k)*(2*k*s-P*B))+(1-2*t)*Q**(-1-k)*(k*s*(V*V-1)-(g-k*l*V)*Q)
    F=t*((s*(e-l)+(1-e*l)*z)*A**-k+(z-l*s)*B**-k)+(1-2*t)*V*Q**-k
    return G,F,s
def X(g,t,e,l,s,a,b):
    k=1-g;x,y=1-a,1-b;r=l*l;q3=r*x*y+a*b;q2=q3+e*l*a*y;q1=q2+e*l*x*b
    return t*(k*(r-e*e*r)*q1**(-1-k)+g*(1+r-2*e*l)*q1**-k)+(1-2*t)*(k*r*q2**(-1-k)+g*(1+r-e*l)*q2**-k)+t*(k*r*q3**(-1-k)+g*(1+r)*q3**-k)
for part in 'RPQ':
    best=99
    for sd in range(8):
        def f(p):
            g=.09375*p[0];t=.5*p[1];e=min(3.1623,1/np.sqrt(max(t,1e-9)))*p[2];l=10**(-4*p[3])*.74;z=1.3*p[4]
            if e*l>1: return 100+e*l
            gap=l*l*(1-t*e*e)
            if gap>1/29: return 90+gap
            if l*z>=1: return 90.
            G,F,s=Gf(g,t,e,l,z)
            if not F>0: return 80.
            if G>0: return 50+min(G,20)
            if part=='R': v=[X(g,t,e,l,s,l*(z+(1.3-z)*p[5]),l*(z+(1.3-z)*p[6]))]
            else:
                a=l*(z+(4-z)*p[5]) if part=='P' else 4*l+(1-4*l)*p[5]
                if a>=1 or (part=='Q' and 4*l>1): return 90.
                b=l*z*p[6]; v=[X(g,t,e,l,s,a,b),X(g,t,e,l,s,b,a)]
            v=min(v); return v if np.isfinite(v) else 99.
        with np.errstate(all='ignore'): q=DE(f,[(1e-6,1)]+[(0,1)]*6,seed=sd,popsize=25,maxiter=600,tol=1e-12)
        if q.fun<best: best=q.fun;bp=q.x
    g=.09375*bp[0];t=.5*bp[1];e=min(3.1623,1/np.sqrt(max(t,1e-9)))*bp[2];l=10**(-4*bp[3])*.74
    print(part,'smallest %.4f at gamma %.4g tau %.4g eta %.4g rho %.4g z %.4g; last two %s'%(best,g,t,e*l,l*l,1.3*bp[4],np.round(bp[5:],4)),flush=True)
