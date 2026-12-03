from mpmath import mp, mpf, findroot, nstr, quad
mp.dps = 60
src = open('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/attack/attack.py').read(); exec(src[src.index('def core').__index__():src.index('D = 1.3')].replace(', M=np', ''))
print('F_R = 0 and G_R = -T = 0 at tau = 1/2, eta = 1 (60 digits): limit value = rho - kappa/2')
for g in ('0.08', '0.1', '0.12'):
    g = mpf(g); t = mpf(1)/2
    for eta in (mpf(1), mpf('.999'), mpf('.99'), mpf('.97')):
        try:
            r, s = findroot(lambda r, s: core(g, t, eta, r, s, 1-s), (t*eta**2*mpf('.965'), mpf('.9')))
            k = 1-g; lim = k*(r-t*eta**2)+g*(1+r-eta); F, T = core(g, t, eta, r, s, 1-s)
            # a configuration just inside: rho slightly larger so F > 0 is tiny; then x = y = 1e-30...
            print('gamma', nstr(g, 4), 'eta', nstr(eta, 4), 'rho', nstr(r, 12), 's', nstr(s, 12), 'limit', nstr(lim, 10), 'residuals', nstr(F, 2), nstr(T, 2))
        except Exception as e: print('gamma', nstr(g, 4), 'eta', nstr(eta, 4), 'no root found:', type(e).__name__)
# true saddle points approaching it
g = mpf('0.12'); t = mpf(1)/2; eta = mpf(1); r, s = findroot(lambda r, s: core(g, t, eta, r, s, 1-s), (mpf('.4825'), mpf('.9')))
for d in ('1e-8', '1e-20'):
    for sg in (1, -1):
        r2 = r+sg*mpf(d); 
        for ds in ('0', '1e-5', '-1e-5'):
            F, T = core(g, t, eta, r2, s+mpf(ds), 1-s-mpf(ds))
            if F > 0 and T >= 0:
                a = 1-mpf(10)**-60 if d == '1e-20' else 1-mpf(10)**-6
                print('saddle-type point: rho', nstr(r2, 12), 's', nstr(s+mpf(ds), 12), 'F_R', nstr(F, 4), 'T', nstr(T, 4), ' X/(S gamma) at x=y=1e-3:', nstr(X(g, t, eta, r2, F, s, mpf('.999'), mpf('.999')), 8), 'at 1e-6', nstr(X(g, t, eta, r2, F, s+mpf(ds), 1-mpf('1e-6'), 1-mpf('1e-6')), 8))
