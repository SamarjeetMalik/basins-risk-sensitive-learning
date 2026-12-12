from basinlib import *
rng = np.random.default_rng(11)
out=0; tries=0; viol=0
while out < 4 and tries < 20000:
    tries+=1
    G=rng.uniform(0.03,0.45); R=rng.uniform(0.01,0.4); E=rng.uniform(0.5,1.0); tl=rng.uniform(0.2,0.48); th=min(0.5,tl+rng.uniform(0.01,0.06))
    if tl*E*E<=R: continue
    R1=(1-tl)*E/R-1
    Cv = R1 + rng.uniform(0.0,0.5)*abs(R1)+1e-3
    if Cv<=0: continue
    al=(tl,R,E,G,Cv); ah=(th,R,E,G,Cv)
    zl,_,p1=zeros(al)
    if not p1 or not any(s=='-+' for _,s in zl): continue
    xs=np.linspace(0.01,0.99,99); XX=Xf(xs[:,None],xs[None,:],*al)
    if np.nanmin(XX)>=0: continue
    zh,_,_=zeros(ah); out+=1
    print('gam=%.4f rho=%.4f eta=%.4f C=%.4f tau=%.4f->%.4f zeros_tau=%s zeros_tau2=%s minX/gam=%.3f' % (G,R,E,Cv,tl,th,[(round(z,5),s) for z,s in zl],[(round(z,5),s) for z,s in zh],np.nanmin(XX)/G), flush=True)
    CTOP[al]=max(z for z,_ in zl); CTOP[ah]=max([z for z,_ in zh] or [0.0])
    for x0 in (0.05,0.3,0.6,0.9):
        Hs=[]
        for a in (al,ah):
            lo,hi=1e-4,1-1e-4
            if inA((x0,lo),a): Hs.append(0.0); continue
            if not inA((x0,hi),a): Hs.append(1.0); continue
            for _ in range(24):
                m=0.5*(lo+hi)
                if inA((x0,m),a): hi=m
                else: lo=m
            Hs.append(hi)
        f=Hs[1]>Hs[0]+1e-6; viol+=f
        print('   x=%.2f H_tau=%.7f H_tau2=%.7f %s'%(x0,Hs[0],Hs[1],'VIOLATION' if f else 'ok'), flush=True)
print('sets',out,'tries',tries,'violations',viol)
