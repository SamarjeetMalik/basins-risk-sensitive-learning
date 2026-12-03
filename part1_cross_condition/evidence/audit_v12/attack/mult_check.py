# 60 digits: local minima chi<0, chi'=0, chi''>0 of a^(1+k) f' and b^(1+k) f' at allowed parameters; also the sign of f there, and whether the parameters have saddle-type points
import mpmath as mp
mp.mp.dps=60
def phi(g,t,e,l,r):
    k=1-g; return t*((e-l+(1-e*l)*r)*(1+2*e*r+r*r)**-k+(r-l)*(1+r*r)**-k)+(1-2*t)*(r+e-l)*(1+e*r+r*r)**-k
for m,(g,t,e,l,r0) in (('a',(.35,.25,1.675,.323,.0288)),('b',(.40205664,.00430289,1.72832272,.51727875,.0348)),('b',(.4,.004,1.73,.5172,.035)),('a',(.46130313,.25918611,2.28582571,.23869270,.2327)),('q',(.35,.25,1.675,.323,.0288))):
    g,t,e,l=[mp.mpf(str(x)) for x in (g,t,e,l)]
    M={'a':lambda r:1+2*e*r+r*r,'b':lambda r:1+r*r,'q':lambda r:1+e*r+r*r}[m]
    chi=lambda r:M(r)**(2-g)*mp.diff(lambda q:phi(g,t,e,l,q),r)
    try: r=mp.findroot(lambda r:mp.diff(chi,r),r0)
    except Exception as ex: print(m,'no stationary point',ex); continue
    fp=lambda r:mp.diff(lambda q:phi(g,t,e,l,q),r)
    sadd=[mp.mpf(j)/50 for j in range(1,1100) if fp(mp.mpf(j)/50)>=0 and phi(g,t,e,l,mp.mpf(j)/50)>0]
    print(m,[mp.nstr(x,9) for x in (g,t,e,l)],'omega',mp.nstr(1/e**2,5),'eta',mp.nstr(e*l,5),'r',mp.nstr(r,12),'chi',mp.nstr(chi(r),8),"chi''",mp.nstr(mp.diff(chi,r,2),8),'phi',mp.nstr(phi(g,t,e,l,r),8),'saddle-type r from',sadd[:1] and mp.nstr(sadd[0],5),'to',sadd[:1] and mp.nstr(sadd[-1],5))
