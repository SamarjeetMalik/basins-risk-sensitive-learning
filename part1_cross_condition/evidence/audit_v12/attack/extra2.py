# (a) 50-digit points on the cross where X/(S gamma) WITHOUT the C term is small or negative; (b) coopsharp grid with the bug of extra.py fixed (extra.py allowed tau < 0)
import mpmath as mp, sys
sys.path.insert(0,'.')
from attack import FG, X
mp.mp.dps=50; one=mp.mpf(1); half=one/2
for gg,rr in(('0.3','0.2410'),('0.4','0.2111'),('0.47','0.1869')):
    g=mp.mpf(gg); rho=mp.mpf(rr); s=mp.findroot(lambda s:FG(g,half,one,rho,s)[1],(.83,.85),solver='anderson')-mp.mpf(10)**-12
    F,G,_=FG(g,half,one,rho,s); print('gamma',gg,'tau 1/2 eta 1 rho',rr,'s',mp.nstr(s,14),'F',mp.nstr(F,8),'G',mp.nstr(G,3),'(x,y)=(s,1): without C',mp.nstr(X(g,half,one,rho,0,s,s,one,1-s,mp.mpf(0)),10),' with C',mp.nstr(X(g,half,one,rho,F,s,s,one,1-s,mp.mpf(0)),10))
for gg in('0.001','0.1','0.3','0.47','0.4999'):
    g=mp.mpf(gg); mn=mp.inf; n=0; arg=None
    for j in range(2,40):
        t=half-mp.mpf(10)**(-j/mp.mpf(4))
        if t<0: continue
        for rr in(1-t,1-t+(half-t)/2,1-t-(half-t)/2,t,1-t-(half-t)):
            if not t<=rr<1: continue
            for ds in [mp.mpf(i)/60 for i in range(1,60)]+[mp.mpf(10)**(-i/mp.mpf(2)) for i in range(2,30)]:
                F=FG(g,t,one,rr,1-ds)[0]
                if F<=0: continue
                for x,y in((mp.mpf('1e-30'),mp.mpf('1e-30')),(1-ds,one),(1-ds,1-ds),(mp.mpf('1e-9'),one)):
                    v=min(X(g,t,one,rr,F,1-ds,x,y,1-x,1-y),X(g,t,one,rr,F,1-ds,y,x,1-y,1-x))/(g*(1+g)/3); n+=1
                    if v<mn: mn=v; arg=[mp.nstr(q,6) for q in(t,rr,1-ds,x,y,F)]
    print('coopsharp, gamma',gg,'points',n,'smallest ratio',mp.nstr(mn,10),arg,flush=True)
