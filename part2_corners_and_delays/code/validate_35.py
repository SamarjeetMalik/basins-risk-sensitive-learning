"""Grid validation of the configurations rescued by (Kc*): parse p, a from find_mp3.log (a to 3 digits),
recompute s, ell as in find_mp3; check g<0 on S (both agents) and X>0 on W; trace separatrices for 5."""
import re, numpy as np, sys
from mpmath import mpf
from scipy.integrate import solve_ivp
from model import Weight, Game
import find_mp as F
rows=[]
for line in open("../logs/find_mp3.log"):
    m=re.search(r"g=([\d.]+) rho=([\d.]+) eta=([\d.]+) tau=([\d.]+) C=(-[\d.]+) OK p=([\d.]+) a=([\deE.+-]+)",line)
    if m: rows.append([float(v) for v in m.groups()])
U=np.load("../logs/mid6_unresolved.npy")
n=bad=0; recs=[]
for g,rho,eta,tau,C,p,a in rows:
    if a<1e-6: continue          # too thin for a float grid
    i=np.argmin(np.abs(U[:,0]-g)+np.abs(U[:,1]-rho)+np.abs(U[:,4]-C)); g,rho,eta,tau,C=U[i,:5]
    sm=float(F.smin_mp(*[mpf(float(v)) for v in (g,rho,eta,tau,C)])); s=sm*(1+1e-6); ell=0.9999/(1+rho)
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g)
    u=np.concatenate([np.geomspace(1e-12,1e-2,80),np.linspace(0.01,0.99,300),1-np.geomspace(1e-2,1e-12,80)]); XX,YY=np.meshgrid(u,u)
    with np.errstate(all="ignore"): G1=gm.g(XX,YY); G2=gm.g(YY,XX); X=gm.X(XX,YY)
    S=XX<=a*(1-YY)**p; Sm=YY<=a*(1-XX)**p; Sq=(XX<=ell)&(YY<=ell); W=~(S|Sm|Sq)
    e1=np.nanmax(G1[S]); e2=np.nanmax(G2[S]); e3=np.nanmin(X[W]); n+=1
    if not (e1<0 and e2<0 and e3>0): bad+=1; print("VIOLATION",g,rho,eta,tau,C,p,a,e1,e2,e3)
    recs.append((g,rho,eta,tau,C))
print("grid-checked",n,"violations",bad); sys.stdout.flush()
def lim(gm,p0,T=2e6):
    th=np.log(np.array(p0)/(1-np.array(p0)))
    sol=solve_ivp(gm.logit_field,(0,T),th,method="LSODA",rtol=1e-10,atol=1e-12)
    pe=1/(1+np.exp(-sol.y[:,-1])); return 1 if pe.min()>0.5 else 0
for g,rho,eta,tau,C in recs[:4]:
    gm=Game(Weight("power",gamma=g),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**g); out=[]
    for d in [1e-3,1e-4]:
        lo,hi=1e-10,0.9999
        if not (lim(gm,(lo,1-d))==0 and lim(gm,(hi,1-d))==1): out.append("bracket?"); continue
        for _ in range(32):
            m=(lo+hi)/2
            if lim(gm,(m,1-d)): hi=m
            else: lo=m
        out.append("%.2e"%((lo+hi)/2))
    print("cfg g=%.3f rho=%.3f eta=%.3f tau=%.4f C=%.5f separatrix x at y=1-1e-3,1e-4:"%(g,rho,eta,tau,C),out); sys.stdout.flush()
