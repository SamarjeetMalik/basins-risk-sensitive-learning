# Compare every bound of cross.cpp with 40-digit values: natural bounds, gradients (mpmath.diff), constants, and the meaning of each code.
import subprocess, sys, random, mpmath as mp
from concurrent.futures import ProcessPoolExecutor
mp.mp.dps=40; A0,R2,UF=8,6,mp.mpf(2.3)
def args(C,v,V2):
    g=v[0]
    if C=='R': R,E,lam,s=v[1],v[2],mp.mpf(1),v[3]; u=1-s; low=s*v[4]; high=1-u*(1-v[5]); al,be=1-low,1-high
    elif C=='B': E=v[2]; R=v[1]*E*E; lam=mp.mpf(1); s=v[3]; u=1-s; low=s*v[4]; high=v[5]; al,be=1-low,1-high
    elif C=='P': R=mp.mpf(1); E,lam=v[1],v[2]; s=1/(1+lam*v[3]); u=v[3]*s; al=u+(A0-u)*v[4]; be=u*v[5]; low,high=1-lam*al,1-lam*be
    else: R=v[1]; E=mp.mpf(1); lam=v[2]; u=v[3]; s=1-lam*u; al=u+(UF-u)*v[4]; be=UF*v[5]; low,high=1-lam*al,1-lam*be
    if V2: return g,R,E,lam,s,u,be,al,high,low
    return g,R,E,lam,s,u,al,be,low,high
def comp(C,v,V2,pl,which):
    g,R,E,lam,s,u,al,be,x,y=args(C,v,V2); k=1-g; eta=lam*E; rho=lam*lam*R
    A=R*s*s+2*E*s*u+u*u; B=R*s*s+u*u; Q=R*s*s+E*s*u+u*u
    Fa=(s*(E-lam*R)+(1-eta)*u)*A**-k+(u-lam*R*s)*B**-k; Fb=(u+s*(E-lam*R))*Q**-k
    if which=='Fa': return Fa
    if which=='Fb': return Fb
    lV=lam*(u+(E-lam*R)*s); V=lV/lam if lam else u+E*s
    if which=='Ga': return A**(-1-k)*(2*k*s*(E*E-R)+(1-2*g)*(1-eta)*A)-B**(-1-k)*(2*k*s*R-(1-2*g)*B)
    if which=='Gb': return Q**(-1-k)*(k*s*(V*V-R)-(g-k*lV)*Q)          # the paper's form, not the one in model.hpp
    if which=='Ja': return 2*((E*E-R)*A**(-1-k)-R*B**(-1-k))
    if which=='Jb': return Q**(-1-k)*(V*V-R-(1+rho-eta)*Q)
    c1,c2,c3,v1,v2,v3,cK,vK=pl
    Z3=R*x*y+al*be; Z2=Z3+E*al*y; Z1=Z2+E*x*be
    f=lambda Z,r,c: k*r*Z**(-1-k)+g*c*Z**-k
    if which=='Xa': return (v1 if c1 else f(Z1,R-E*E,1+rho-2*eta))+(v3 if c3 else f(Z3,R,1+rho))
    if which=='Xb': return v2 if c2 else f(Z2,R,1+rho-eta)
    if which=='K': return s**(1-2*g)*(x*y)**-k
    K=vK if cK else s**(1-2*g)*(x*y)**-k
    if which=='Ca': return g*lam*K*Fa
    if which=='Cb': return g*lam*K*Fb
def work(a):
    cs,line,seed=a; rnd=random.Random(seed); C=cs[0]; V2=cs[1]=='2'; w=line.split(); code=int(w[0]); h=[float.fromhex(x) if 'x' in x else float(x) for x in w[1:]]
    lo=[mp.mpf(x) for x in h[0:14:2]]; hi=[mp.mpf(x) for x in h[1:14:2]]; st=dict(pt=0,nat=0,grad=0,const=0,code=0,bad=0,codes={},gwid=0); bads=[]
    def bad(*q): st['bad']+=1; bads.append((code,)+tuple(str(z) for z in q))
    if C!='Q':
        ok1,ok2,c1,c2,c3,cK=[int(x) for x in h[14:20]]; thr=h[20]; v1,v2,v3,vK=h[21:25]; rest=h[25:]; names=['Fa','Fb','Ga','Gb','Ja','Jb','Xa','Xb']; nat={n:(rest[2*i],rest[2*i+1]) for i,n in enumerate(names)}; rest=rest[16:]
        gn=['Fa','Ga','Gb','Ja','Xa','Xb','Ca','Cb']; G={n:rest[14*i:14*i+14] for i,n in enumerate(gn)}; dbg=rest[112:118]; assert len(dbg)==6; pl=(c1,c2,c3,v1,v2,v3,cK,vK)
    for rep in range(3):
        p=[(l if (z:=rnd.random())<.1 else h_ if z<.2 else l+(h_-l)*mp.mpf(rnd.random())) for l,h_ in zip(lo,hi)]
        if rep==0: p=[(l+h_)/2 for l,h_ in zip(lo,hi)]
        t,v=p[0],p[1:]
        try:
            if C=='Q':
                g,e,a,hh,r,c=v; l=hh*a
                if l<=0 or a<=0 or e*l>1 or e<=0 : continue
                s=1/(1+l*r); z=r*s; b=l*z*c; x,y=(1-a,1-b) if not V2 else (1-b,1-a)
                if x<0 or y<=0: continue
                gg,R,E,lam,u,al,be=g,mp.mpf(1),e,l,z,(1-x)/l,(1-y)/l; k=1-g
                A=1+2*e*r+r*r;B=1+r*r;Q_=1+e*r+r*r
                Gv=t*(A**(-1-k)*(2*k*(e*e-1)*(1+l*r)+(1-2*g)*(1-e*l)*A)-B**(-1-k)*(2*k*(1+l*r)-(1-2*g)*B))+(1-2*t)*Q_**(-1-k)*(k*(r+e-l)*(e+2*r)-Q_)
                rho=l*l; eta=e*l; q3=rho*x*y+(1-x)*(1-y); q2=q3+eta*(1-x)*y; q1=q2+eta*x*(1-y); f=lambda Z,rr,c_: k*rr*Z**(-1-k)+g*c_*Z**-k
                X=t*(f(q1,rho-eta**2,1+rho-2*eta)+f(q3,rho,1+rho))+(1-2*t)*f(q2,rho,1+rho-eta); st['pt']+=1
                if code: st['code']+=1; st['codes'][code]=st['codes'].get(code,0)+1
                if code==2 and not Gv>0: bad('G',Gv,p)
                if code==3 and not X>mp.mpf(0.23): bad('X',X,p)
                if code==5: bad('empty',p)
                continue
            val={n:comp(C,v,V2,(0,0,0,0,0,0,0,0),n) for n in ('Fa','Fb','Ga','Gb','Ja','Jb','Xa','Xb')}
        except (ZeroDivisionError,ValueError): continue
        if any(mp.im(q)!=0 for q in val.values()): continue
        lam=args(C,v,V2)[3]; s=args(C,v,V2)[4]
        if not(0<s) : continue
        st['pt']+=1
        if ok1:
            for n in names:
                st['nat']+=1
                if not nat[n][0]<=val[n] or (n[0]!='X' and not val[n]<=nat[n][1]): bad('nat',n,nat[n],val[n],p)
        m=lambda n:t*val[n+'a']+(1-2*t)*val[n+'b']
        F,Gv,J,X=m('F'),m('G'),m('J'),m('X'); M=mp.mpf(0.23)*(lam**(2*(1-v[0])) if lam else 0)
        if not M<=thr: bad('thr',M,thr)
        if ok2 and dbg[0]>=1:                                # the mean-value lower bound itself, at both tau ends
            for i_ in range(int(dbg[0])):
                tt=(lo[0],hi[0])[i_]; mm=lambda n:tt*comp(C,v,V2,pl,n+'a')+(1-2*tt)*comp(C,v,V2,pl,n+'b')
                try: h_=mm('X')+(dbg[1]*mm('C') if dbg[1] else 0)+dbg[2]*mm('GJ'[int(dbg[3])-2])-thr
                except (ZeroDivisionError,ValueError): continue
                st['mv']=st.get('mv',0)+1
                if not dbg[4+i_]<=h_: bad('mv',dbg,h_,p)
        if code:
            st['codes'][code]=st['codes'].get(code,0)+1; st['code']+=1
            if code==1 and F>0: bad('F',F,p)
            if code==2 and not(Gv>0 or J>0): bad('GJ',Gv,J,p)
            if code in(3,4) and F>0 and Gv<=0:
                st['xtest']=st.get('xtest',0)+1
                _,_,_,_,s,_,_,_,x,y=args(C,v,V2)
                Xt=X+(v[0]*lam*comp(C,v,V2,None or (0,)*8,'K')*F if x*y>0 else mp.inf)
                if not Xt>M: bad('X',Xt,M,p)
            if code==5:
                g_,R_,E_,l_=args(C,v,V2)[:4]
                if (C=='R' and v[1]>=v[2]**2/10) or (C=='P' and v[1]*v[2]<=1) or (C in 'BC' and v[1]<t): bad('empty',p)
        if ok2 and rep<2:
            for nm,tc,vc,zz in (('1',c1,v1,0),('2',c2,v2,0),('3',c3,v3,0)):
                if tc:
                    g_,R_,E_,l_,s_,u_,al_,be_,x_,y_=args(C,v,V2); k=1-g_; rho=l_*l_*R_; eta=l_*E_; Z3=R_*x_*y_+al_*be_; Z2=Z3+E_*al_*y_; Z1=Z2+E_*x_*be_
                    Z,rr,cc={'1':(Z1,R_-E_**2,1+rho-2*eta),'2':(Z2,R_,1+rho-eta),'3':(Z3,R_,1+rho)}[nm]
                    if Z>0:
                        st['const']+=1
                        if not vc<=k*rr*Z**(-1-k)+g_*cc*Z**-k: bad('const',nm)
            if cK:
                x_,y_=args(C,v,V2)[8:]
                if x_*y_>0:
                    st['const']+=1
                    if not vK<=comp(C,v,V2,(0,)*8,'K'): bad('constK',vK,comp(C,v,V2,(0,)*8,'K'))
            # gradients at interior points (moved inside so that the difference quotient stays in the domain)
            q=[l+(h_-l)*(mp.mpf(1)/4+mp.mpf(rnd.random())/2) for l,h_ in zip(lo[1:],hi[1:])]
            for n in (gn if rep==0 else gn[4:]):
                i=rnd.randrange(6)
                if hi[i+1]<=lo[i+1]: continue
                try: d=mp.diff(lambda z:comp(C,q[:i]+[z]+q[i+1:],V2,pl,n),q[i],h=mp.mpf(10)**-18*min(1,(hi[i+1]-lo[i+1])*1000))
                except (ZeroDivisionError,ValueError): continue
                if mp.im(d)!=0: continue
                a_,b_=G[n][2+2*i],G[n][3+2*i]; st['grad']+=1; eps=mp.mpf(10)**-13*(1+abs(d))
                if not a_-eps<=d<=b_+eps: bad('grad',n,i,a_,b_,d,q)
    return st,bads
if __name__=='__main__':
    cs,n,seed=sys.argv[1],sys.argv[2],int(sys.argv[3]); lines=subprocess.run(['./fuzz',cs,n,str(seed)]+sys.argv[4:5],capture_output=True,text=True).stdout.strip().split('\n')
    tot={};B=[]
    with ProcessPoolExecutor(8) as ex:
        for st,b in ex.map(work,[(cs,l,seed*1000003+i) for i,l in enumerate(lines)],chunksize=50):
            for k,v in st.items():
                if k=='codes':
                    for c,m in v.items(): tot.setdefault('codes',{}); tot['codes'][c]=tot['codes'].get(c,0)+m
                else: tot[k]=tot.get(k,0)+v
            B+=b
    print(cs,*sys.argv[4:5],'boxes',n,'seed',seed,tot); [print('   VIOLATION',b) for b in B[:6]]
