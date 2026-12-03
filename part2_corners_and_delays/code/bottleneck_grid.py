"""Off-diagonal bottleneck: worst case of T_eps * sqrt(eps) over starts with min p >= m0.
Worked example (G,L,S)=(6,2,1), rho=1/2, eta=1, lam=2.3, gamma=1/4, tau=0.35; C = sup R_tau + eps."""
import numpy as np, sys, json
from scipy.integrate import solve_ivp
from model import Weight, Game
from check_model import zb, Rb, kap
m0, m1 = 0.05, 0.95
def T(game, p, tmax):
    if min(p)>=m1: return 0.0
    th0=np.log(np.array(p)/(1-np.array(p)))
    lo=np.log(m1/(1-m1))
    ev=lambda t,th: min(th)-lo; ev.terminal=True; ev.direction=1
    sol=solve_ivp(game.logit_field,(0,tmax),th0,method="LSODA",events=ev,rtol=1e-9,atol=1e-11)
    return sol.t_events[0][0] if len(sol.t_events[0]) else np.inf
grid=np.round(np.concatenate([np.linspace(0.05,0.95,19),[0.98,0.995]]),4)
out={}
for eps in [1e-3,1e-4,1e-5,1e-6]:
    game=Game(Weight("power",gamma=0.25),6,2,1,0.5,1.0,0.35,2.3,Cshift=Rb-0.4+eps)
    rows=[]
    for i,a in enumerate(grid):
        for b in grid[i:]:
            t=T(game,(a,b),50*kap/np.sqrt(eps)+5000)
            rows.append((a,b,t*np.sqrt(eps)))
    rows.sort(key=lambda r:-r[2])
    out[eps]=rows
    print(f"eps={eps:g}  max T*sqrt(eps)={rows[0][2]:.2f} at {rows[0][:2]}  diag(0.05)={[r for r in rows if r[0]==0.05 and r[1]==0.05][0][2]:.2f}  kappa*={kap:.2f}")
    sys.stdout.flush()
json.dump({str(k):v for k,v in out.items()},open("../logs/bottleneck_grid.json","w"))
