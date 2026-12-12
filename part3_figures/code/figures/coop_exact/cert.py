"""Interval certification that X(x,y) >= X(1,1) on (0,1]^2 for given parameters (power weighting).
Uses only (5.1) (verified against model.py and finite differences of J in num.py), the monotonicity of
the k=2,3 terms and of the risky term (positive coefficients, negative exponents), and bilinearity of Q_k.
Corner box: certified by sup dX/dx <= 0 on the box and sup dX/dy <= 0 on the edge x=1 of the box."""
import sys
from mpmath import iv, mp, mpf
iv.dps=30
def run(g,r,e,t,C,maxdepth=40):
    g,r,e,t,C=[iv.mpf(str(v)) if not isinstance(v,tuple) else iv.mpf(v) for v in (g,r,e,t,C)]
    k=1-g
    a=(t,1-2*t,t); c=(1+r-2*e,1+r-e,1+r); vr=(r-e*e,r,r)
    def Qc(x,y):
        Q3=r*x*y+(1-x)*(1-y); Q2=Q3+e*(1-x)*y; Q1=Q2+e*x*(1-y); return (Q1,Q2,Q3)
    def Qbox(xl,xh,yl,yh):
        cs=[Qc(iv.mpf(x),iv.mpf(y)) for x in (xl,xh) for y in (yl,yh)]
        out=[]
        for i in range(3):
            lo=min(q[i].a for q in cs); hi=max(q[i].b for q in cs); out.append(iv.mpf([lo,hi]))
        return out
    def term(i,Q): return a[i]*(k*vr[i]*Q**(g-2)+g*c[i]*Q**(g-1))
    X11=g*C*r**g + term(0,r)+term(1,r)+term(2,r)   # X/g at (1,1)
    def Xlow(xl,xh,yl,yh):
        Q=Qbox(xl,xh,yl,yh)
        s=g*C*r**g*(iv.mpf(xh)*iv.mpf(yh))**(-k)            # decreasing in xy
        s+=term(0,Q[0])                                     # Q1 >= min(rho,eta) > 0
        s+=term(1,iv.mpf(Q[1].b))+term(2,iv.mpf(Q[2].b))    # decreasing in Q
        return s.a
    def dterm(i,Q,dQ): return -a[i]*k*dQ*Q**(g-3)*((2-g)*vr[i]+g*c[i]*Q)
    def dX(xl,xh,yl,yh,wrt):
        X_=iv.mpf([xl,xh]); Y_=iv.mpf([yl,yh]); Q=Qbox(xl,xh,yl,yh)
        if wrt=='x':
            d2=r*Y_-(1-Y_+e*Y_); dQ=(d2+e*(1-Y_),d2,d2+e*Y_)
            s=-k*g*C*r**g*X_**(-k-1)*Y_**(-k)
        else:
            d3=r*X_-(1-X_); d2=d3+e*(1-X_); dQ=(d2-e*X_,d2,d3)
            s=-k*g*C*r**g*Y_**(-k-1)*X_**(-k)
        for i in range(3): s+=dterm(i,Q[i],dQ[i])
        return s.b
    target=X11.b
    stack=[(mpf(0),mpf(1),mpf(0),mpf(1),0)]; nbox=0; corner_ok=False; fail=None
    while stack:
        xl,xh,yl,yh,d=stack.pop(); nbox+=1
        if xh==1 and yh==1 and xh-xl<mpf('0.05'):
            if dX(xl,xh,yl,yh,'x')<=0 and dX(1,1,yl,yh,'y')<=0: corner_ok=True; continue
        elif Xlow(xl,xh,yl,yh)>target: continue
        if d>=maxdepth: fail=(xl,xh,yl,yh); break
        xm=(xl+xh)/2; ym=(yl+yh)/2
        stack+= [(xl,xm,yl,ym,d+1),(xm,xh,yl,ym,d+1),(xl,xm,ym,yh,d+1),(xm,xh,ym,yh,d+1)]
    return (fail is None and corner_ok), nbox, X11, fail
if __name__=='__main__':
    sets=[(0.5,0.2,1,0.5,1.0),(0.25,0.28,1,0.5,0.0),(0.1,0.05,0.7,0.5,2.0),(0.9,0.05,1,0.5,5.0),
          (0.005,0.25,1,0.5,0.4659),(0.3,0.01,0.3,0.4,0.0),(0.7,0.1,0.8,0.3,10.0),(0.25,0.28,1,0.5,0.62874)]
    from num import h
    for p in sets:
        print(p,'h(rho)<=0:',h(p[1],p[0],p[1],p[2],p[3])<=0, run(*p)[:3] if True else '')
        sys.stdout.flush()
