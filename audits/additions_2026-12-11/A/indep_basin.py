# Independent check of Corollary B (A_tau subset of A_tau') where tau*eta^2>rho and X<0 somewhere.
import sympy as sp, numpy as np
from scipy.integrate import solve_ivp
x,y,tau,rho,eta,gam,C = sp.symbols('x y tau rho eta gam C', positive=True)
Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
J = tau*Q1**gam + (1-2*tau)*Q2**gam + tau*Q3**gam + C*rho**gam*(x*y)**gam
g = sp.diff(J, x); X = sp.diff(g, y)
gf = sp.lambdify((x,y,tau,rho,eta,gam,C), g, 'numpy')
Xf = sp.lambdify((x,y,tau,rho,eta,gam,C), X, 'numpy')
rng = np.random.default_rng(7)
def Dz(z,a): return z*gf(z,z,*a)
def zeros(a):
    zs = np.concatenate([np.logspace(-8,-1,3000), np.linspace(0.1,1-1e-8,20000)])
    v = Dz(zs,a); idx = np.where(np.sign(v[:-1])*np.sign(v[1:])<0)[0]
    return [(zs[i], '+-' if v[i]>0 else '-+') for i in idx], v[0]>0, v[-1]>0
def classify(p, a, ctop, T=2e5):
    # +1: m exceeds ctop+0.01 (then in A by Prop 3.4(a), since D>0 on (ctop,1)); -1: M below ctop-0.01 and stays (checked at end)
    if min(p) > ctop+0.01: return 1
    th = np.log(np.array(p)/(1-np.array(p)))
    def F(t,s):
        p1=1/(1+np.exp(-s[0])); p2=1/(1+np.exp(-s[1]))
        return [p1*(1-p1)*gf(p1,p2,*a), p2*(1-p2)*gf(p2,p1,*a)]
    up = lambda t,s: min(1/(1+np.exp(-s[0])),1/(1+np.exp(-s[1]))) - (ctop+0.01); up.terminal=True; up.direction=1
    r = solve_ivp(F,[0,T],th,method='LSODA',rtol=1e-10,atol=1e-12,events=up)
    q = 1/(1+np.exp(-r.y[:,-1]))
    if r.status == 1: return 1
    if q.max() < ctop - 1e-3: return -1
    return 0
def inA(p,a):
    c = CTOP[a]
    v = classify(p,a,c)
    if v == 0: raise RuntimeError('undecided at %s %s' % (p,a))
    return v == 1
CTOP = {}
found = 0; tested = 0; viol = 0
while found < 6 and tested < 4000:
    tested += 1
    G = rng.uniform(0.05,0.6); R = rng.uniform(0.005,0.3); E = rng.uniform(0.6,1.0)
    tl = rng.uniform(0.25,0.48); th = min(0.5, tl + rng.uniform(0.005,0.05))
    if tl*E*E <= R: continue
    Cv = rng.uniform(0.05,3.0)
    al = (tl,R,E,G,Cv); ah = (th,R,E,G,Cv)
    zl, pos0, pos1 = zeros(al)
    if not pos1 or not any(s=='-+' for _,s in zl): continue   # need (1,1) attracting & a saddle
    xs = np.linspace(0.02,0.98,60); XX = Xf(xs[:,None], xs[None,:], *al)
    if np.nanmin(XX) >= 0: continue
    found += 1
    CTOP[al] = max(z for z,_ in zl); zh,_,_ = zeros(ah); CTOP[ah] = max([z for z,_ in zh] or [0.0])
    print('params gam=%.4f rho=%.4f eta=%.4f C=%.4f tau=%.4f tau2=%.4f zeros_low=%s minX/gam=%.3f' % (G,R,E,Cv,tl,th,[(round(z,4),s) for z,s in zl], np.nanmin(XX)/G))
    for x0 in (0.05, 0.2, 0.4, 0.6, 0.8, 0.95):
        Hs = []
        for a in (al, ah):
            lo, hi = 1e-4, 1-1e-4
            if inA((x0,lo),a): Hs.append(0.0); continue
            if not inA((x0,hi),a): Hs.append(1.0); continue
            for _ in range(28):
                m = 0.5*(lo+hi)
                if inA((x0,m),a): hi = m
                else: lo = m
            Hs.append(hi)
        flag = Hs[1] > Hs[0] + 1e-6
        viol += flag
        print('   x=%.2f  H_tau=%.7f  H_tau2=%.7f  %s' % (x0, Hs[0], Hs[1], 'VIOLATION' if flag else 'ok'))
print('sets', found, 'violations', viol)
