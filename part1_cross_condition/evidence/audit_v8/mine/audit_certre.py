"""Is my re-prover honest?  (1) emptiness of saved boxes decided with exact rationals; (2) its g and W bounds against exact values at points inside saved boxes
that satisfy om/kappa = p/(1-p)."""
import ctypes, numpy as np, sys
from fractions import Fraction as F
sys.argv=['x','0']; b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
exec(open(b+'audit_v8/mine/search.py').read().split("rng=np.random.default_rng(7)")[0])
P=ctypes.POINTER(ctypes.c_double); L=ctypes.CDLL(b+'audit_v8/mine/libcert.dylib'); L.cert_eval.argtypes=[P,P,ctypes.c_int,ctypes.c_double,P]; out=(ctypes.c_double*2)()
rng=np.random.default_rng(3); z=np.load(b+'gap_to_one/as_run/runs/cert_m025_leaves.npz'); lo,hi,code=z['lo'],z['hi'],z['code']
I=rng.choice(len(lo),60000,replace=False); st=dict(empty_exact=0,mine_empty=0,mine_empty_wrong=0); lab={2:0,4:0,5:0}; labE={2:0,4:0,5:0}; nc=vg=vW=0; g4=0; g4n=0
for i in I:
    l,h=np.ascontiguousarray(lo[i]),np.ascontiguousarray(hi[i]); c=int(code[i]); lab[c]+=1
    k0,k1,o0,o1,p0,p1=[F(float(t)) for t in (l[0],h[0],l[3],h[3],l[7],h[7])]
    # exists kappa>0, om>0, p in box with om(1-p)=kappa p ?  range of om(1-p)-kappa p contains 0
    ex=(o1*(1-p0)-k0*p0<0) or (o0*(1-p1)-k1*p1>0); st['empty_exact']+=ex; labE[c]+=ex
    r=L.cert_eval(l.ctypes.data_as(P),h.ctypes.data_as(P),5,.25,out); other=(h[3]<=.25 and h[4]<=.25) or F(float(l[3]))+F(float(l[4]))+F(float(l[5]))>=4
    st['mine_empty']+=(r==5); st['mine_empty_wrong']+=(r==5 and not(ex or other))
    if ex or other: continue
    L.cert_eval(l.ctypes.data_as(P),h.ctypes.data_as(P),2,.25,out); gl,Wl=out[0],out[1]
    if c==4: g4n+=1; g4+=gl>0
    for t in range(6):
        f=rng.choice([0,1,rng.random()],8); q=l+f*(h-l); k,tau,eta,om,u,ep,v,p=q
        # put on the surface
        if p<1 and l[3]<=k*p/(1-p)<=h[3]: om=k*p/(1-p)
        elif p>0 and l[0]<=om*(1-p)/p<=h[0]: k=om*(1-p)/p
        else: continue
        if k<1e-13 or om<=0 or eta<=0 or om+u+ep>=4 or (om<=.25 and u<=.25): continue
        qm=u*ep if ep<=u else (u+ep)**2/4; qq=v*qm; S=u+ep; al=S/2+np.sqrt(max((S/2)**2-qq,0)); be=qq/al; nc+=1
        for ori in (0,1):
            W,g,f_=wk(k,tau,eta,om,u,max(al-u,0),be,ori); vg+= gl>g+1e-12*(1+abs(g)); vW+= Wl>W+1e-8+1e-14/k*(1)
print(st,'labels in sample',lab,'of which exactly without any point (p-relation):',labE); print('points compared',nc,'violations g,W',vg,vW,'; nonempty label-4 boxes where my g bound is already > 0:',g4,'of',g4n)
