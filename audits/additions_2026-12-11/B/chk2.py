import numpy as np, random, sys
random.seed(int(sys.argv[1]))
def F(s,g,r,e,t):
    k=1-g; d=1-s
    P3=r*s*s+d*d; P2=P3+e*s*d; P1=P3+2*e*s*d
    n1=(e-r)*s+(1-e)*d; n2=(e-r)*s+d; n3=d-r*s
    return t*n1*P1**-k+(1-2*t)*n2*P2**-k+t*n3*P3**-k
def Xg(x,y,g,r,e,t):  # X0/gamma
    k=1-g; Q3=r*x*y+(1-x)*(1-y); Q2=Q3+e*(1-x)*y; Q1=Q2+e*x*(1-y)
    c=(1+r-2*e,1+r-e,1+r); vr=(r-e*e,r,r); a=(t,1-2*t,t); Q=(Q1,Q2,Q3)
    return sum(a[i]*Q[i]**(-1-k)*(k*vr[i]+g*c[i]*Q[i]) for i in range(3))
s=np.linspace(1e-6,1-1e-7,40001)
pat={}; viol=0; nearT=0; B3bad=0; n=0; minratio=1e9
G=np.linspace(1e-4,1,301)
for it in range(int(sys.argv[2])):
    mode=it%2
    t=random.uniform(.3,.5) if mode else random.uniform(0,.5)
    e=random.uniform(.8,1) if mode else random.uniform(.05,1)
    g=10**random.uniform(-4,np.log10(.5)) if mode else random.uniform(0.001,.999)
    r=random.uniform(.6,1)*t*e*e
    if r<=0 or r>=1: continue
    n+=1
    f=F(s,g,r,e,t)
    sg=np.sign(f); ch=np.where(sg[:-1]!=sg[1:])[0]
    # near-touch: local minima of |f| small relative
    af=np.abs(f); lm=np.where((af[1:-1]<af[:-2])&(af[1:-1]<af[2:])&(af[1:-1]<1e-6))[0]
    if len(lm)>len(ch): nearT+=1
    key=len(ch); pat[key]=pat.get(key,0)+1
    if t*e*(3-2*g)<=1 and len(ch)>0: B3bad+=1
    if len(ch)>=2:
        lo=s[ch[0]]; hi=s[ch[-2]] if len(ch)>=2 else lo
        mu=0.23 if g<.5 else (1-g)/4
        xs=np.unique(np.concatenate([G,[lo,hi]]))
        X,Y=np.meshgrid(xs,xs)
        mask=(np.maximum(X,Y)>=lo)&(np.minimum(X,Y)<=hi)
        v=Xg(X[mask],Y[mask],g,r,e,t)
        mr=v.min()/mu; minratio=min(minratio,mr)
        if mr<1: viol+=1; print('VIOL',g,r,e,t,v.min())
print('n',n,'patterns(#signchanges)',pat,'nearTouch',nearT,'B3 violations',B3bad,'cross viol',viol,'min ratio',minratio)
