"""my box bounds (prove.cpp eval) against my cancellation-free point values: 1.5 million random boxes in both charts and orientations."""
import ctypes, numpy as np, sys
sys.argv=['x','0']; b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
exec(open(b+'audit_v8/mine/search.py').read().split("rng=np.random.default_rng(7)")[0])
P=ctypes.POINTER(ctypes.c_double); L=ctypes.CDLL(b+'audit_v8/mine/libmine.dylib'); L.box_eval.argtypes=[ctypes.c_int]*2+[P]*3; out=(ctypes.c_double*2)()
rng=np.random.default_rng(99); tot=0; v=[0,0,0]; certW=certg=0; mn=9
for ch in (1,2):
  for ori in (0,1):
    n=700000; pick=lambda *a:np.choose(rng.integers(0,len(a),n),a); lu=lambda x:10**(-x*rng.random(n))
    R=np.array([.051,4,.5,1,4,4,4.]) if ch==1 else np.array([.25,4,.5,1,4,4,4.]); L0=np.array([0,0,0,0,.25 if ch==1 else 0,0,0])
    c0=R[0]*pick(np.ones(n),rng.random(n),lu(11)); c1=4*pick(rng.random(n),lu(1.5),lu(12)); tau=.5*pick(np.ones(n),rng.random(n),1-lu(11),np.zeros(n)); eta=pick(np.ones(n),rng.random(n),1-.99*lu(9),lu(9))
    u=pick(4*rng.random(n),.25+rng.random(n),np.full(n,.2500001),4*lu(9)); d=pick(np.zeros(n),np.zeros(n),4*rng.random(n),lu(12)); m=np.minimum(pick(np.zeros(n),4*rng.random(n),lu(12),u+d),u+d)
    if ch==1: k=c0;om=c0*c1
    else: om=c1;k=c0*c1
    ok=(k<=.051)&(u>=L0[4])&((om>.25)|(u>.25))&(om+u+d+m<4-1e-9)&(k>0); PT=np.stack([c0,c1,tau,eta,u,d,m],1)[ok]; k,om=k[ok],om[ok]; n=len(k)
    w=(R-L0)*10**(-9*rng.random((n,1))*rng.random((n,7)))*rng.random((n,7))*(rng.random((n,7))<.8)*rng.choice([1,.1,.01,1e-4],(n,1)); f=rng.choice([0,1,.5,.1],(n,7))
    lo=np.minimum(np.maximum(PT-f*w,L0),PT); hi=np.maximum(np.minimum(PT+(1-f)*w,R),PT); lo=np.ascontiguousarray(lo);hi=np.ascontiguousarray(hi)
    c0,c1,tau,eta,u,d,m=PT.T
    W,g,ff=wk(k,tau,eta,om,u,d,m,ori); mn=min(mn,ff.min()); al=lo.ctypes.data; ah=hi.ctypes.data
    for i in range(n):
        c=L.box_eval(ch,ori,ctypes.cast(al+56*i,P),ctypes.cast(ah+56*i,P),out); tot+=1
        if c==5: v[0]+=1; print('EMPTY',PT[i],lo[i],hi[i]); continue
        if out[0]>g[i]+1e-12*(1+abs(g[i])): v[1]+=1; print('g',PT[i],out[0],g[i])
        if out[1]>W[i]+1e-8+1e-15/k[i]: v[2]+=1; print('W',PT[i],out[1],W[i])
        certg+=c==2;certW+=c==4
print('boxes',tot,'violations empty,g,W',v,'certified g,W',certg,certW,' smallest f seen',mn)
