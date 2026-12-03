import ctypes, numpy as np, sys
sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
import mpmath as mp; mp.mp.dps=60; M=mp.mpf
from defs import *
L=ctypes.CDLL('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine/libmine.dylib')
P=ctypes.POINTER(ctypes.c_double); D=ctypes.c_double
L.elem.argtypes=[D,D,P]; L.ellb.argtypes=[D]*4+[P]; L.box_eval.argtypes=[ctypes.c_int]*2+[P]*3
out=(D*4)(); rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
bad=0; w=0
for i in range(40000):
    x=float(10**rng.uniform(-200,200)) if i%2 else float(1+rng.normal()*10**rng.uniform(-15,0)); x=abs(x)+1e-280
    L.elem(x,x,out); t=mp.log(M(x)); bad+= not (M(out[0])<=t<=M(out[1])); w=max(w,(out[1]-out[0])/max(1e-300,abs(float(t))) if abs(float(t))>1e-3 else 0)
    z=float(rng.normal()*10**rng.uniform(-18,2.7)); z=max(min(z,590),-590); L.elem(z,z,out); t=mp.exp(M(z)); bad+= not (M(out[2])<=t<=M(out[3])); w=max(w,(out[3]-out[2])/float(t))
print('exp/log: 80000 comparisons, violations',bad,'max rel width',w)
bad=0
for i in range(30000):
    y=float(10**rng.uniform(-30,2)); k=float(.051*10**(-rng.uniform(0,20))); dy=y*10**rng.uniform(-10,0); dk=k*rng.uniform(0,1)
    L.ellb(y,y+dy,max(k-dk,0),min(k+dk,.051),out)
    for yy in (y,y+dy):
        t=(1-M(yy)**(-M(k)))/M(k) if k>1e-12 else (-mp.expm1(-M(k)*mp.log(M(yy))))/M(k)
        bad+= not (M(out[0])<=t<=M(out[1]))
print('ell: 60000 comparisons, violations',bad)
# boxes
cnt=0; vg=vW=ve=0; sl=[]; slg=[]
R1=np.array([[0,.051],[0,4],[0,.5],[0,1],[.25,4],[0,4],[0,4]]); R2=np.array([[0,.25],[0,4],[0,.5],[0,1],[0,4],[0,4],[0,4]])
while cnt<N:
    ch=int(rng.integers(1,3)); ori=int(rng.integers(0,2)); RR=R1 if ch==1 else R2
    eta=rng.choice([1.,rng.random(),10**(-8*rng.random())]); tau=rng.choice([.5,.5*rng.random(),0.,.5-10**(-9*rng.random()-1)])
    if ch==1:
        c0=.051*10**(-rng.random()*rng.choice([.1,1,12])); c1=rng.choice([4*rng.random(),10**(-12*rng.random())]); k=c0; 
        om=c0*c1; u=rng.choice([.25+3.75*rng.random(),1+rng.normal()*.1,.25])
    else:
        c1=rng.choice([4*rng.random(),10**(-12*rng.random())]); c0=rng.choice([.25*rng.random(),.25*10**(-12*rng.random())]); om=c1; u=rng.choice([4*rng.random(),10**(-12*rng.random()),.25,1+.1*rng.normal()])
        if c0*c1>.051: continue
        k=c0*c1
    if u<0: continue
    if om<=.25 and u<=.25: continue
    d=rng.choice([0,0,4*rng.random(),10**(-12*rng.random())]); m=rng.choice([0,(u+d)*rng.random(),u+d,10**(-12*rng.random())]); m=min(m,u+d)
    if om+u+d+m>=4: continue
    pt=np.array([c0,c1,tau,eta,u,d,m]); wd=(RR[:,1]-RR[:,0])*10**(-10*rng.random()*rng.random(7)) * rng.choice([0,1],7,p=[.3,.7])*rng.choice([1,1e-3,1e-6])
    fr=rng.random(7); lo=np.maximum(pt-fr*wd,RR[:,0]); hi=np.minimum(pt+(1-fr)*wd,RR[:,1])
    lo=np.minimum(lo,pt); hi=np.maximum(hi,pt)
    code=L.box_eval(ch,ori,lo.ctypes.data_as(P),hi.ctypes.data_as(P),out); g_,W_=out[0],out[1]; cnt+=1
    if code==5: ve+=1; print('EMPTY',ch,pt,lo,hi); continue
    # exact point values from the definition
    c0,c1,tau,eta,u,d,m=[M(float(t)) for t in pt]
    if ch==1: k=c0; om=k*c1
    else: om=c1; k=om*c0
    if k==0: continue
    g=1-k; rho=k*eta**2*om; s=1-k*eta*u; al,be=(u+d,m) if ori==0 else (m,u+d); x=1-k*eta*al; y=1-k*eta*be
    with mp.workdps(110):
        C=R(s,g,tau,eta,rho,k*eta*u); h=M(10)**-40
        if cnt%40==0: Rp=mp.diff(lambda t:R(t,g,tau,eta,rho,1-t),s,h=M(10)**-45)     # numerical derivative from the definition
        # exact derivative of the diagonal function via 2nd-order data: d/ds[ D(s) ] = Jxx + Jxy on diagonal; Jxx from each Q (Qxx = 0)
        def Dp(s,dl):
            Q3=rho*s*s+dl*dl; Q2=Q3+eta*dl*s; Q1=Q2+eta*s*dl
            qx=[rho*s-dl+eta*(dl-s), rho*s-dl-eta*s, rho*s-dl]; qy=[qx[0], rho*s-dl+eta*dl, qx[2]]; cc=[1+rho-2*eta,1+rho-eta,1+rho]
            t0=t1=M(0)
            for w_,Q,a_,b_,c_ in zip((tau,1-2*tau,tau),(Q1,Q2,Q3),qx,qy,cc):
                t0+=w_*g*Q**(g-1)*a_; t1+=w_*g*((g-1)*Q**(g-2)*a_*(a_+b_)+Q**(g-1)*c_)
            return t0,t1
        t0,t1=Dp(s,k*eta*u); r=1/(g*rho**g); Cc=-t0*r*s**(1-2*g); Rprime=-r*(t1*s**(1-2*g)+(1-2*g)*s**(-2*g)*t0)
        assert abs(Cc/C-1)<M(10)**-50
        if cnt%40==0: assert abs(Rp/Rprime-1)<M(10)**-15, (Rp,Rprime)
        sc=(k*eta**2)**-k; X=J(x,y,g,tau,eta,rho,C,k*eta*al,k*eta*be).xy/g
        xi=X/sc; gg=Rprime*s**(2*g)*rho**g/sc; W=(xi+gg)/k
    if not M(g_)<=gg: vg+=1; print('G',ch,ori,pt,g_,gg)
    if not M(W_)<=W: vW+=1; print('W',ch,ori,pt,W_,W)
    if wd.max()<1e-6 and W_>-1e200: sl.append(float(W-M(W_))); slg.append(float(gg-M(g_)))
print('boxes',cnt,'violations: empty',ve,'g',vg,'W',vW,' median slack on small boxes: W/kappa %.4g, g %.4g'%(np.median(sl),np.median(slg)), 'min', min(sl),min(slg))
