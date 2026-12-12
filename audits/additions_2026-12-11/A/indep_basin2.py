from basinlib import *
sets = [ (0.07682784392744396, 0.005078327067007634, 0.8916320098283335, 0.8543301281846157, 0.45951608744685757, 0.5),
         (0.1, 0.05, 1.0, None, 0.40, 0.45) ]
for G,R,E,Cv,tl,th in sets:
    if Cv is None:
        # pick C giving a saddle at tau_low: scan
        for Cv in np.linspace(0.05,3,300):
            zl,_,p1 = zeros((tl,R,E,G,Cv))
            if p1 and any(s=='-+' for _,s in zl): break
    al=(tl,R,E,G,Cv); ah=(th,R,E,G,Cv)
    zl,_,p1 = zeros(al); zh,_,p1h = zeros(ah)
    xs = np.linspace(0.01,0.99,99); XX = Xf(xs[:,None], xs[None,:], *al)
    print('gam=%g rho=%g eta=%g C=%.4f tau=%g->%g  zeros_tau=%s (D>0 near1:%s) zeros_tau2=%s  minX/gam(tau)=%.3f' % (G,R,E,Cv,tl,th,[(round(z,5),s) for z,s in zl],p1,[(round(z,5),s) for z,s in zh],np.nanmin(XX)/G))
    if not p1: continue
    CTOP[al] = max([z for z,_ in zl] or [0.0]); CTOP[ah] = max([z for z,_ in zh] or [0.0])
    for x0 in (0.05, 0.2, 0.4, 0.6, 0.8, 0.95):
        Hs=[]
        for a in (al,ah):
            lo,hi=1e-4,1-1e-4
            if inA((x0,lo),a): Hs.append(0.0); continue
            if not inA((x0,hi),a): Hs.append(1.0); continue
            for _ in range(26):
                m=0.5*(lo+hi)
                if inA((x0,m),a): hi=m
                else: lo=m
            Hs.append(hi)
        print('   x=%.2f H_tau=%.7f H_tau2=%.7f %s' % (x0,Hs[0],Hs[1],'VIOLATION' if Hs[1]>Hs[0]+1e-6 else 'ok'))
