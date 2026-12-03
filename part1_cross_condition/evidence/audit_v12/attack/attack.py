# Numerical attack (float search, then 50 digits).  Raw variables; own formulas.  usage: attack.py SEED0 NSEEDS
import numpy as np, mpmath as mp, sys
from scipy.optimize import differential_evolution as DE, minimize
from multiprocessing import Pool
mp.mp.dps=50
def FG(g,t,eta,rho,s,u=None):
    d=1-s if u is None else u; k=1-g; P=1-2*g; B=rho*s*s+d*d; Q=B+eta*s*d; A=Q+eta*s*d
    F=t*(((eta-rho)*s+(1-eta)*d)*A**-k+(d-rho*s)*B**-k)+(1-2*t)*(d+(eta-rho)*s)*Q**-k
    G=t*(A**(-1-k)*(2*k*s*(eta*eta-rho)+P*(1-eta)*A)-B**(-1-k)*(2*k*s*rho-P*B))+(1-2*t)*Q**(-1-k)*(k*(d+(eta-rho)*s)*(eta*s+2*d)-Q)
    return F,G,B**-k
def X(g,t,eta,rho,F,s,x,y,a,b):
    k=1-g; q3=rho*x*y+a*b; q2=q3+eta*a*y; q1=q2+eta*x*b
    return g*F*s**(1-2*g)*(x*y)**-k+t*(k*(rho-eta*eta)*q1**(-1-k)+g*(1+rho-2*eta)*q1**-k)+(1-2*t)*(k*rho*q2**(-1-k)+g*(1+rho-eta)*q2**-k)+t*(k*rho*q3**(-1-k)+g*(1+rho)*q3**-k)
def point(p,side,g0,g1):
    g=g0+(g1-g0)*p[0]; t=.5*p[1]; eta=p[2] if p[7]<.7 else 10**(-5*p[2])
    w=.1+9.9*p[3]**2 if side=='any' else (t*p[3] if side=='lo' else None)
    rho=w*eta*eta if w is not None else t*eta*eta+(1-t*eta*eta)*p[3]**3
    if p[8]<.5: d=p[4]
    else: d=min(1,np.sqrt(max(rho,0))*8*p[4])
    return g,t,eta,rho,d
def val(p,mode,side,g0,g1):
    g,t,eta,rho,d=point(p,side,g0,g1)
    if not(0<rho<1 and 0<d<1 and 0<eta<=1): return 1e3,None
    s=1-d; F,G,sc=FG(g,t,eta,rho,s,d)
    if not F>0: return 800+min(100,-F/sc),None
    if mode in('cross','cross0','sq') and G>0: return 500+min(200,G/sc/10),None
    if mode=='om': return (rho/eta**2 if G<=0 else 500+min(200,G/sc/10)),None
    if mode=='r': return (-(d/s/np.sqrt(rho)) if G<=0 else 500+min(200,G/sc/10)),None
    if mode=='z': return (-(d/np.sqrt(rho)) if G<=0 else 500+min(200,G/sc/10)),None
    low=s*p[5]; a=d+s*(1-p[5])
    if mode in('cross','cross0'): b=d*(1-p[6]); hi=1-b
    else: hi=p[6]; b=1-hi
    if low<=0 or hi<=0: return 900.,None
    Fc=F if mode!='cross0' else 0.
    v1=X(g,t,eta,rho,Fc,s,low,hi,a,b); v2=X(g,t,eta,rho,Fc,s,hi,low,b,a); v=min(v1,v2)
    if mode=='coop': v=v/(g*(1+g)/3)
    return (v if np.isfinite(v) else 1e3),(g,t,eta,rho,s,low,hi,v1<=v2)
def job(a):
    mode,side,g0,g1,sd=a
    with np.errstate(all='ignore'):
        q=DE(lambda p:val(p,mode,side,g0,g1)[0],[(1e-9,1)]+[(0,1)]*8,seed=sd,popsize=18,maxiter=700,tol=1e-13)
        q2=minimize(lambda p:val(np.clip(p,0,1),mode,side,g0,g1)[0],q.x,method='Nelder-Mead',options=dict(maxiter=8000,xatol=1e-13,fatol=1e-15)); p=np.clip(q2.x,0,1) if q2.fun<q.fun else q.x
    return a,float(min(q.fun,q2.fun)),[float(z) for z in p]
def exact(p,mode,side,g0,g1):
    g,t,eta,rho,d=[mp.mpf(float(z)) for z in point(p,side,g0,g1)]; s=1-d; F,G,_=FG(g,t,eta,rho,s); info=''
    v=None; low=s*mp.mpf(float(p[5]))
    if mode in('cross','cross0'): hi=1-d*(1-mp.mpf(float(p[6])))
    else: hi=mp.mpf(float(p[6]))
    if mode in('cross','cross0','sq','coop') and low>0 and hi>0:
        Fc=F if mode!='cross0' else 0; v=min(X(g,t,eta,rho,Fc,s,low,hi,1-low,1-hi),X(g,t,eta,rho,Fc,s,hi,low,1-hi,1-low))
        if mode=='coop': v=v/(g*(1+g)/3)
    return 'F %s G %s'%(mp.nstr(F,6),mp.nstr(G,3)),(mp.nstr(v,14) if v is not None else ''),'g %s tau %s eta %s rho %s s %s omega %s low %s high %s'%tuple(mp.nstr(z,9) for z in (g,t,eta,rho,s,rho/eta**2,low,hi))
if __name__=='__main__':
    s0,ns=int(sys.argv[1]),int(sys.argv[2]); L=[]
    for sd in range(s0,s0+ns):
        for b in ((0,.01),(.01,.05),(.05,.12),(.12,.2),(.2,.3),(.3,.4),(.4,.47),(.47,.4999)):
            for side in('lo','hi'): L.append(('cross',side,*b,sd))
        for b in ((0,.05),(.05,.12),(.12,.2),(.2,.3),(.3,.4),(.4,.47)): L.append(('cross0','any',*b,sd))
        L+=[('sq','lo',.47,.4999,sd),('coop','hi',1e-6,.1,sd),('coop','hi',.1,.47,sd),('coop','hi',.47,.4999,sd),('sq','hi',.47,.4999,sd),('sq','any',.12,.1200001,sd)]
        for b in ((0,.3),(.3,.47),(.47,.5)): L.append(('om','lo',*b,sd)); L.append(('om','hi',*b,sd))
        L+=[('r','any',0,.47,sd),('z','any',0,.47,sd)]
    best={}
    with Pool(8) as P:
        for a,v,p in P.imap_unordered(job,L,chunksize=1):
            if a[:4] not in best or v<best[a[:4]][0]: best[a[:4]]=(v,p)
    for k,(v,p) in best.items(): print(*k,'| %.10g |'%v,*exact(p,*k),flush=True)
