"""verify_gap.tests (frozen copy) against my own cancellation-free values (checked against J at 100 digits): random boxes, incl. sharp edges;
plus NaN/inf instrumentation of the log on every saved box; plus point tests of their exp/log against mpmath."""
import sys, numpy as np
b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
sys.path.insert(0,b+'gap_to_one/as_run/gap_to_one'); sys.path.insert(0,b+'audit_v8/mine')
import verify_gap as G
sys.argv=['x','0']; exec(open(b+'audit_v8/mine/search.py').read().split("rng=np.random.default_rng(7)")[0])
print('module file',G.__file__, G.V1.__file__)
rng=np.random.default_rng(20261201)
R=np.array([.051,.5,1,4,4,4,1,1.]); tot=0; vg=vW=ve=0; comp=[0,0]; cert=[0,0]; ms=9;mg=9
def lu(n,lo): return 10**(-lo*rng.random(n))
for rep in range(60):
    n=200000
    pick=lambda *a: np.choose(rng.integers(0,len(a),n),a)
    k=.051*pick(np.ones(n),rng.random(n),lu(n,3),lu(n,11)); tau=pick(.5*np.ones(n),.5*rng.random(n),.5-.5*lu(n,11),0*k); eta=pick(np.ones(n),rng.random(n),1-.99*lu(n,9),lu(n,9))
    om=np.minimum(pick(4*rng.random(n),k*10**(6*rng.random(n)-3),lu(n,12)*4,.25*np.ones(n)),4); u=pick(4*rng.random(n),.25+rng.random(n),lu(n,9)*4,.25+1e-12+0*k)
    ep=pick(0*k,4*rng.random(n),u,u*rng.random(n),lu(n,12),u*(1+1e-9*rng.normal(size=n))); ep=np.abs(ep); v=pick(0*k,np.ones(n),rng.random(n),lu(n,10))
    ok=((om>.25)|(u>.25))&(om+u+ep<4-1e-9); k,tau,eta,om,u,ep,v=[z[ok] for z in (k,tau,eta,om,u,ep,v)]; n=len(k)
    p=om/(om+k); P=np.stack([k,tau,eta,om,u,ep,v,p],1)
    w=R*10**(-9*rng.random((n,1))*rng.random((n,8)))*rng.random((n,8))*(rng.random((n,8))<.8)*rng.choice([1,1e-1,1e-2,1e-4],(n,1))
    f=rng.choice([0,1,.5,.1],(n,8)); lo=np.maximum(P-f*w,0);hi=np.minimum(P+(1-f)*w,R); lo=np.minimum(lo,P);hi=np.maximum(hi,P)
    lo[:,7]=np.maximum(lo[:,7]-4e-16,0);hi[:,7]=np.minimum(hi[:,7]+4e-16,1)
    code,W,g=G.evaluate(lo,hi); tot+=n; ve+=int((code==5).sum())
    qm=np.where(ep<=u,u*ep,(u+ep)**2/4); q=v*qm; S=u+ep
    # roots al>=be without cancellation
    al=S/2+np.sqrt(np.maximum((S/2)**2-q,0)); be=q/al
    d=np.maximum(al-u,0); 
    for ori in (0,1):
        with np.errstate(all='ignore'): Wt,gt,ft=wk(k,tau,eta,om,u,d,be,ori)
        # rounding of d,be (1e-16) is amplified by 1/kappa in W0/kappa: allow for it
        tol=1e-9+1e-14/k
        m=(W>-1e299)&np.isfinite(Wt); comp[0]+=int(m.sum()); bad=m&(W>Wt+tol); vW+=int(bad.sum()); 
        if bad.any(): i=np.where(bad)[0][0]; print('W viol',P[i],lo[i],hi[i],W[i],Wt[i])
        m=(g>-1e299)&np.isfinite(gt)&(ft>0); comp[1]+=int(m.sum()); bad=m&(g>gt+1e-12*(1+abs(gt))); vg+=int(bad.sum())
        if bad.any(): i=np.where(bad)[0][0]; print('g viol',P[i],lo[i],hi[i],g[i],gt[i])
        cert[0]+=int(((code==4)).sum());cert[1]+=int((code==2).sum())
print('boxes',tot,'comparisons W,g',comp,'violations W,g,empty',vW,vg,ve,' boxes (x2) it certified by W, g',cert)
# instrumentation
cnt=dict(calls=0,nan=0,inf=0,neg=0)
old=G._oldlog
def inst(x):
    cnt['calls']+=x.lo.size; cnt['nan']+=int((np.isnan(x.lo)|np.isnan(x.hi)).sum()); cnt['inf']+=int((np.isinf(x.lo)|np.isinf(x.hi)).sum()); cnt['neg']+=int((x.hi<=0).sum()); return old(x)
G._oldlog=inst
for nm,mar in (('cert_m0',0.),('cert_m025',.25)):
    z=np.load(b+f'gap_to_one/as_run/runs/{nm}_leaves.npz'); lo,hi,cd=z['lo'],z['hi'],z['code']; G.SPOIL=mar; diff=0
    for i in range(0,len(lo),50000):
        c,_,_=G.evaluate(lo[i:i+50000],hi[i:i+50000]); diff+=int((c!=cd[i:i+50000]).sum())
    print(nm,'re-evaluated all',len(lo),'boxes; label differences',diff,' log inputs so far',cnt)
    m=cd==4; print('   W boxes touching kappa=0:',int((m&(lo[:,0]==0)).sum()),' touching om=0:',int((m&(lo[:,3]==0)).sum()),' both and p straddling',int((m&(lo[:,0]==0)&(lo[:,3]==0)).sum()),
       ' W boxes with om.lo=u.lo=0 (clamp case):',int(((cd!=5)&(lo[:,3]==0)&(lo[:,4]==0)).sum()),' min kappa.hi',hi[:,0].min())
bad=0
x=np.concatenate([10**rng.uniform(-299,290,20000),1+rng.normal(size=20000)*10**rng.uniform(-15,-1,20000)]); x=np.abs(x)
l=G.FB.log(G.FI(x,x)); y=np.concatenate([rng.uniform(-690,690,20000),rng.normal(size=20000)*10**rng.uniform(-15,0,20000)]); e=G.FB.exp(G.FI(y,y))
mp.mp.dps=40
for i in range(len(x)):
    t=mp.log(mp.mpf(float(x[i]))); bad+=not(mp.mpf(float(l.lo[i]))<=t<=mp.mpf(float(l.hi[i])))
    t=mp.exp(mp.mpf(float(y[i]))); bad+=not(mp.mpf(float(e.lo[i]))<=t<=mp.mpf(float(e.hi[i])))
print('their exp/log: 80000 point comparisons, violations',bad)
