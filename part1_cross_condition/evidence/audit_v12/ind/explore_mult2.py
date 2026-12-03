# for each multiplier: minimise, over parameters, max(chi, |chi'|, -chi'')-type violation: maximise depth of a local minimum with chi<0 (dense local grids + random restarts)
import numpy as np, mpmath as mp
from scipy.optimize import differential_evolution as DE
def jets(g,t,e,l,r,mult):
    # value and r-derivatives by mpmath-free formula: complex-step-free, use high-order finite differences in longdouble
    h=1e-3
    def chi(r):
        k=1-g;P=1-2*g;w=1+l*r;a=1+2*e*r+r*r;b=1+r*r;q=1+e*r+r*r
        p=-(t*(a**(-1-k)*(2*k*(e*e-1)*w+P*(1-e*l)*a)-b**(-1-k)*(2*k*w-P*b))+(1-2*t)*q**(-1-k)*(k*(r+e-l)*(e+2*r)-q))
        return p*{'b':b**(1+k),'q':q**(1+k),'a':a**(1+k),'q2':q*q,'b2':b*b,'qb':q*b**k,'bq':b*q**k,'q1.5':q**(1.5+k),'(1+r)2':(1+r)**(2+2*k),'sq':(b+e*r/2)**(1+k)}[mult]
    f=[chi(r+i*h) for i in (-2,-1,0,1,2)]
    return f[2],(f[0]-8*f[1]+8*f[3]-f[4])/(12*h),(-f[0]+16*f[1]-30*f[2]+16*f[3]-f[4])/(12*h*h)
for m in ('b','a','q','q2','b2','qb','bq','q1.5','(1+r)2','sq'):
    best=(1e9,None)
    for sd in range(3):
        def ob(x):
            g=.47*x[0];t=.5*x[1];e=10**.5*x[2];l=x[3]*min(1,1/max(e,1e-9));r=22*x[4]**2
            c,d1,d2=jets(g,t,e,l,max(r,.0021),m); s=1+abs(c)
            return max(c/s, abs(d1)/(1+abs(d1)), -d2/(1+abs(d2)))
        q=DE(ob,[(0,1)]*5,seed=sd,popsize=30,maxiter=400,tol=1e-12)
        if q.fun<best[0]:
            x=q.x;e=10**.5*x[2]; best=(q.fun,(.47*x[0],.5*x[1],e,x[3]*min(1,1/e),22*x[4]**2))
    print(m,'smallest max(chi,|chi\'|,-chi\'\'), scaled (<=0 means the test fails):',best, jets(*best[1],m),flush=True)
