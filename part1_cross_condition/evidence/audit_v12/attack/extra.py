import numpy as np, mpmath as mp, sys
from scipy.optimize import differential_evolution as DE, minimize
sys.path.insert(0,'.')
from attack import FG, X
mp.mp.dps=50
warn=np.errstate(all='ignore'); warn.__enter__()
# 1. lem:smallomega: smallest scaled G and J for omega <= 0.1 and omega s^2+u^2 >= 1/16, any sign of F; and the corner B <= 1/16 (max of G alone there)
def so(x,corner):
    g=.5*x[0];t=.5*x[1];eta=10**(-6*x[2]) if x[5]<.5 else x[2];om=.1*x[3]
    if corner: B=.0625*x[4]**3; h=x[6]; u=np.sqrt(B)*h; om=min(.1,B*(1-h*h)); s=1-eta*u
    else: u=min(10**(-1+3*x[4]),(1-1e-12)/max(eta,1e-12)) if eta>0 else 1; s=1-eta*u
    if not(eta>0 and 0<s<1 and u>0 and om>0): return 1.
    b=om*s*s+u*u
    if not corner and b<.0625: return 1.+(.0625-b)
    k=1-g;P=1-2*g;q=b+s*u;a=q+s*u;m=u/s
    ga=a**(-1-k)*(2*k*(1-om)*(1+eta*m)*s*s+P*(1-eta)*a)-b**(-1-k)*(2*k*om*(1+eta*m)*s*s-P*b); gb=q**(-1-k)*(k*(u+s*(1-eta*om))*(s+2*u)-q)
    return (t*ga+(1-2*t)*gb)/(b**-k)
for corner in (0,1):
    r=min((DE(so,[(0,1)]*7,args=(corner,),seed=s,popsize=25,maxiter=800,tol=1e-13) for s in range(4)),key=lambda z:z.fun); print('omega<=0.1,','corner B<=1/16' if corner else 'B>=1/16',': smallest G/B^-k (any sign of F)',r.fun,[float('%.4g'%v) for v in r.x],flush=True)
# 2. smallest X0 (no C term) at (s,1) with G = 0 < F, tau = 1/2, eta = 1, by gamma; and over all low, high for the same ranges
def x0(p,g0,g1,full):
    g=g0+(g1-g0)*p[0]; rho=.05+.45*p[1]; s=p[2]; t=.5-(.1*p[3] if full else 0); eta=1-(.2*p[4] if full else 0)
    if not 0<s<1: return 9
    F,G,_=FG(g,t,eta,rho,s)
    if F<=0: return 900
    if G>0: return 500+G
    low=s*(1-.3*p[5]**2*full); hi=1-(1-s)*p[6]*full
    return min(X(g,t,eta,rho,0,s,low,hi,1-low,1-hi),X(g,t,eta,rho,0,s,hi,low,1-hi,1-low))
for b in((0,.05),(.05,.12),(.12,.2),(.2,.3),(.3,.4),(.4,.47)):
    out=[]
    for full in(0,1):
        r=min((DE(x0,[(0,1)]*7,args=(*b,full),seed=s,popsize=25,maxiter=600,tol=1e-13) for s in range(3)),key=lambda z:z.fun); p=r.x; out.append('%.5f at g %.4f rho %.4f s %.4f'%(r.fun,b[0]+(b[1]-b[0])*p[0],.05+.45*p[1],p[2]))
    print('cross without the C term, gamma in',b,': tau=1/2, eta=1, (s,1):',out[0],'| near that edge, 7 variables:',out[1],flush=True)
# 3. the limit at gamma = 0.12
g=mp.mpf('0.12'); sol=mp.findroot(lambda r,s:[FG(g,mp.mpf('.5'),mp.mpf(1),r,s)[0],FG(g,mp.mpf('.5'),mp.mpf(1),r,s)[1]],(.4829,.9179)); r,s=sol
print('gamma 0.12 limit: rho',mp.nstr(r,10),'s',mp.nstr(s,10),'limit',mp.nstr((1-g)*(r-mp.mpf('.5'))+g*r,12))
for eps in('1e-6','1e-9','1e-14'):                           # real points: s slightly smaller, so that F > 0 > G?
    e=mp.mpf(eps)
    best=None
    for dr in(-1,0,1):
        for ds in(-1,1,-5,5):
            F,G,_=FG(g,mp.mpf('.5'),mp.mpf(1),r+dr*e,s+ds*e)
            if F>0 and G<=0:
                x=mp.mpf('1e-4'); v=X(g,mp.mpf('.5'),mp.mpf(1),r+dr*e,F,s+ds*e,x,x,1-x,1-x); best=min(best,v) if best else v
    print('   eps',eps,'smallest X/(S gamma) at x=y=1e-4 with F > 0 >= G:',mp.nstr(best,10) if best else None)
# 4. lem:coopsharp near its extremal corner (50 digits): gamma, tau->1/2, eta->1, rho->1/2
for gg in('0.001','0.1','0.3','0.47','0.4999'):
    g=mp.mpf(gg); mn=mp.inf
    for j in range(1,40):
        t=mp.mpf('.5')-mp.mpf(10)**(-j/mp.mpf(4)); rho=1-t-mp.mpf(0)
        for rr in(rho,rho+mp.mpf(10)**(-j/mp.mpf(4))/2,rho-mp.mpf(10)**(-j/mp.mpf(4))/2):
            if rr<t: continue
            for ds in [mp.mpf(i)/60 for i in range(1,60)]+[mp.mpf(10)**(-i/mp.mpf(2)) for i in range(2,30)]:
                F=FG(g,t,mp.mpf(1),rr,1-ds)[0]
                if F<=0: continue
                for x,y in((mp.mpf('1e-30'),mp.mpf('1e-30')),(1-ds,mp.mpf(1)),(1-ds,1-ds)):
                    if min(x,y)<=1-ds: mn=min(mn,min(X(g,t,mp.mpf(1),rr,F,1-ds,x,y,1-x,1-y),X(g,t,mp.mpf(1),rr,F,1-ds,y,x,1-y,1-x))/(g*(1+g)/3))
    print('coopsharp, gamma',gg,'smallest ratio on a structured grid',mp.nstr(mn,8),flush=True)
