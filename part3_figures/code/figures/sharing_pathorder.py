# Remark 7.5 (paths can cross). Independent re-derivation of g = dJ/dx with sympy from (2.1)-(2.3), S = 1;
# fixed-step RK4 at three step sizes and DOP853. Written in a fresh-context AI audit, 11 Dec 2026.
# Independent re-derivation: g = d/dx J via sympy from the paper's (2.1)-(2.3); own RK4 integrator.
import sympy as sp, numpy as np, mpmath as mp
x,y,tau,rho,eta,gam,C = sp.symbols('x y tau rho eta gam C', positive=True)
Q3 = rho*x*y + (1-x)*(1-y); Q2 = Q3 + eta*(1-x)*y; Q1 = Q2 + eta*x*(1-y)
J = tau*Q1**gam + (1-2*tau)*Q2**gam + tau*Q3**gam + C*rho**gam*(x*y)**gam
g = sp.diff(J, x)
gf = sp.lambdify((x,y,tau,rho,eta,gam,C), g, 'numpy')
gm = sp.lambdify((x,y,tau,rho,eta,gam,C), g, 'mpmath')
P = dict(gam=0.07682784392744396, rho=0.005078327067007634, eta=0.8916320098283335, C=0.8543301281846157)
tl, th = 0.45951608744685757, 0.5
th0 = np.array([5.400145512257568, 4.175883496360676])
def F(t_, th, ta, mpm=False):
    if mpm:
        p1 = 1/(1+mp.exp(-th[0])); p2 = 1/(1+mp.exp(-th[1]))
        f = gm
    else:
        p1 = 1/(1+np.exp(-th[0])); p2 = 1/(1+np.exp(-th[1])); f = gf
    a = (ta, P['rho'], P['eta'], P['gam'], P['C'])
    return [p1*(1-p1)*f(p1,p2,*a), p2*(1-p2)*f(p2,p1,*a)]
def rk4(ta, T, h, mpm=False):
    s = [mp.mpf(v) for v in th0] if mpm else th0.copy()
    n = int(round(T/h)); out = {}
    for i in range(n):
        k1 = F(0,s,ta,mpm); s2=[s[j]+h/2*k1[j] for j in range(2)]
        k2 = F(0,s2,ta,mpm); s3=[s[j]+h/2*k2[j] for j in range(2)]
        k3 = F(0,s3,ta,mpm); s4=[s[j]+h*k3[j] for j in range(2)]
        k4 = F(0,s4,ta,mpm)
        s = [s[j]+h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]) for j in range(2)]
    return s
# sanity: c = (F^th - F^tl) componentwise sign along path, and tau*eta^2-rho
print('tau*eta^2 - rho =', tl*P['eta']**2 - P['rho'])
for h in (0.05, 0.025, 0.0125):
    a = rk4(tl, 357, h); b = rk4(th, 357, h)
    print('h=%g low=(%.11f, %.11f) high=(%.11f, %.11f) diff agent2 = %.10e diff agent1 = %.6e' % (h, a[0],a[1],b[0],b[1], b[1]-a[1], b[0]-a[0]))
# scan time window for sign of agent-2 difference
from scipy.integrate import solve_ivp
ts = np.linspace(0, 1000, 20001)
A = solve_ivp(lambda t,s: F(t,s,tl), [0,1000], th0, method='DOP853', rtol=1e-13, atol=1e-15, t_eval=ts)
B = solve_ivp(lambda t,s: F(t,s,th), [0,1000], th0, method='DOP853', rtol=1e-13, atol=1e-15, t_eval=ts)
d = B.y - A.y
neg2 = ts[d[1]<0]; neg1 = ts[d[0]<0]
print('agent2 negative on t in [%g, %g], n=%d; min diff %.6e at t=%g' % (neg2.min(), neg2.max(), len(neg2), d[1].min(), ts[d[1].argmin()]))
print('agent1 negative count', len(neg1))
print('final p low', 1/(1+np.exp(-A.y[:,-1])), 'high', 1/(1+np.exp(-B.y[:,-1])))
