# hostile minimisation of X/(S gamma)/gamma for rho>=tau eta^2, F>0, min(x,y)<=s, gamma<1/2 (floating/mp; not a proof)
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from formulas_margin import *
import numpy as np
mp.mp.dps=30
rng=np.random.default_rng(5); best=[]
def val(v):
    g=0.5*1/(1+np.exp(-v[0]));t=.5/(1+np.exp(-v[1]));eta=1/(1+np.exp(-v[2]));r0=t*eta*eta;rho=r0+(1-r0)*1/(1+np.exp(-v[3]));dl=1/(1+np.exp(-v[4]));a=1/(1+np.exp(-v[5]));w=1/(1+np.exp(-v[6]))
    if rho>=1: return 9,9,None
    s=1-dl; F,G=[float(q) for q in C.FG(*map(M_,(g,t,eta,rho,dl)))]
    if not F>0: return 9,9,None
    b=dl+(1-dl)*w
    if b>=1 or a>=1 or s<=0: return 9,9,None
    m=9
    for A_,B_ in((a,b),(b,a)): m=min(m,float(C.Xab(M_(g),M_(t),M_(eta),M_(rho),M_(F),M_(s),M_(A_),M_(B_))))
    lb=(1-g)*(rho-r0)+g/3
    return m/g, m-lb,(g,t,eta,rho,dl,a,b,F)
out=[]
for st in range(12):
    cur=rng.normal(0,3,7)*np.array([1,1,1,1,1,1,1]);f=val(cur)[0];sg=2.
    for it in range(700):
        c=cur+rng.normal(0,sg,7)*(rng.random(7)<.5);fc=val(c)[0]
        if fc<f: cur,f=c,fc
        elif it%25==24: sg=max(.05,sg*.85)
    out.append((f,val(cur)[1],val(cur)[2]))
out.sort(key=lambda q:q[0]); print("smallest X/(S g)/g found", out[0]); print("smallest slack vs kappa(rho-tau eta^2)+gamma/3:", min(o[1] for o in out))
