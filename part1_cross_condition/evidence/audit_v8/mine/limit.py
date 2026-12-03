import sys; sys.path.insert(0,'/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine')
import mpmath as mp; from defs import *; mp.mp.dps=120
h=lambda U:(1-mp.mpf(1)/2-2*mp.log(2)+1/(2*U)+mp.log(1+U)+2*U/(1+U))/2
U=mp.findroot(lambda t:mp.diff(h,t),mp.mpf('.6')); print('limit formula min',mp.nstr(h(U),12),'at U',mp.nstr(U,8),'1/U',mp.nstr(1/U,8))
g2=lambda U:mp.sqrt(U)*h(U); U2=mp.findroot(lambda t:mp.diff(g2,t),mp.mpf('.4')); print('in units of sqrt(rho): min over c=kappa/sqrt(rho) is',mp.nstr(g2(U2),8),'at c =',mp.nstr(mp.sqrt(U2),6),'; at c=1:',mp.nstr(g2(mp.mpf(1)),6),' c=1.2:',mp.nstr(g2(mp.mpf('1.44')),6))
for kk in ('1e-4','1e-8','1e-16'):
    k=mp.mpf(kk)
    for c in (mp.sqrt(U2),mp.mpf(1)):
        rho=(k/c)**2; g=1-k; tau=mp.mpf(1)/2; eta=mp.mpf(1)
        def Rp(u): 
            s=1-k*u; return mp.diff(lambda t:R(t,g,tau,eta,rho,1-t),s,h=k*mp.mpf(10)**-40)
        lo,hi=mp.mpf('.3'),mp.mpf(2)
        for _ in range(60):
            m=(lo+hi)/2
            if Rp(m)>0: lo=m
            else: hi=m
        d=k*hi; C=R(1-d,g,tau,eta,rho,d); X=J(mp.mpf(1),1-d,g,tau,eta,rho,C,mp.mpf(0),d).xy/g
        print('kappa',kk,'c',mp.nstr(c,5),'X(1,s)/(S gamma sqrt rho) at the fold:',mp.nstr(X/mp.sqrt(rho),8),' /kappa:',mp.nstr(X/k,8))
