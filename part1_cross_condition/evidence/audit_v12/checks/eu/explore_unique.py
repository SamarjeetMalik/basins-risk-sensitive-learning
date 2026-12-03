"""Float exploration: is {p : f'(p) >= 0} an interval for gamma < 1/2?  f(p) = R_tau rho^gamma, p = (1-s)/s.  And which psi = h f' has no interior
local minimum with psi <= 0 (that would prove it)?"""
import numpy as np, sys
def parts(g, t, e, r, p):
    k=1-g;P=1-2*g;a=r+2*e*p+p*p;b=r+p*p;q=r+e*p+p*p;V=e-r+p
    na=2*k*(e*e-r)*(1+p)+P*(1-e)*a; nb=2*k*r*(1+p)-P*b; nq=k*(1+p)*(V*V-r*(1+p)**2)/(1+p) if False else None
    return k,P,a,b,q,V,na,nb
def f(g,t,e,r,p):
    k,P,a,b,q,V,na,nb=parts(g,t,e,r,p)
    return t*((e-r+(1-e)*p)*a**-k+(p-r)*b**-k)+(1-2*t)*V*q**-k
def fp(g,t,e,r,p):                                          # derivative, direct product rule
    k,P,a,b,q,V,na,nb=parts(g,t,e,r,p)
    d=lambda N,N1,D,D1: D**-k*(N1-k*N*D1/D)
    return t*(d(e-r+(1-e)*p,1-e,a,2*(e+p))+d(p-r,1.,b,2*p))+(1-2*t)*d(V,1.,q,e+2*p)
if __name__=='__main__':
    rng=np.random.default_rng(1); N=int(sys.argv[1]); p=np.logspace(-9,9,6000); names=None; bad={}; worst={}; multi=0; has=0; chk=0.
    for i in range(N):
        g=rng.choice([.5*rng.random(),.5*10**(-6*rng.random()),.5-.5*10**(-5*rng.random())]); t=rng.choice([.5,.5*rng.random(),.5-10**(-4*rng.random())*.4]); e=rng.choice([1.,rng.random(),10**(-5*rng.random())])
        r=rng.choice([rng.random(),e*e*10**(-1.2+2*rng.random()),t*e*e*rng.random(),t*e*e,10**(-8*rng.random())])
        if not 0<r<1 or g<=0 or g>=.5: continue
        P=p*np.sqrt(r); F=f(g,t,e,r,P); D=fp(g,t,e,r,P); k=1-g; b=r+P*P; a=r+2*e*P+P*P; q=r+e*P+P*P
        pos=(D>=0)&(F>0); n=np.sum(pos[1:]&~pos[:-1])+pos[0]; has+=n>0
        if n>1:
            multi+=1
            if multi<6: print('several intervals', n, (g,t,e,r), P[np.where(pos[1:]!=pos[:-1])[0]])
        if n==0: continue
        M={'b^(1+k)':b**(1+k),'a^(1+k)':a**(1+k),'q^(1+k)':q**(1+k),'b^(1+k)/(1+p)':b**(1+k)/(1+P),'b^k':b**k,'1':np.ones_like(P),'b^(1+k)/(r+p)':b**(1+k)/(np.sqrt(r)+P),'a^(1+k)/(1+p)':a**(1+k)/(1+P)}
        lp=P
        for m,h in M.items():
            psi=h*D; loc=(psi[1:-1]<psi[:-2])&(psi[1:-1]<psi[2:])&(psi[1:-1]<=0)&(F[1:-1]>0)
            # relative size, to ignore rounding noise
            sc=h[1:-1]*(b[1:-1]**-k*(1+np.abs(P[1:-1]-r)*2*P[1:-1]/b[1:-1])); dep=np.minimum(psi[:-2],psi[2:])-psi[1:-1]
            if (loc&(dep>1e-9*sc)).any(): bad[m]=bad.get(m,0)+1; worst.setdefault(m,(g,t,e,r,P[1:-1][loc&(dep>1e-9*sc)][0]))
            # concavity in p (second divided difference)
            s1=(psi[1:]-psi[:-1])/(P[1:]-P[:-1]); noise=np.abs(s1[1:]-s1[:-1])>1e-7*(np.abs(s1[1:])+np.abs(s1[:-1]))
            if ((s1[1:]>s1[:-1])&noise&(F[1:-1]>0)&(np.abs(dep)>1e-11*sc)).any(): bad[m+' not concave']=bad.get(m+' not concave',0)+1
    print('configurations with saddle-type points', has, '; with several intervals', multi)
    for m in M: print('%-16s local min with psi <= 0 in %d, not concave somewhere in %d'%(m,bad.get(m,0),bad.get(m+' not concave',0)), worst.get(m))
