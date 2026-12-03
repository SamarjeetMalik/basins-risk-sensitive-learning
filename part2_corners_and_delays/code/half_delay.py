"""Half-delay check: start on the strong stable manifold (from audit A1: (0.4102285, 0.55)) and the diagonal start at zbar."""
import numpy as np
from scipy.integrate import solve_ivp
from model import Weight, Game
from check_model import zb, Rb, kap
m1=0.95
def T(game,p,tmax):
    th0=np.log(np.array(p)/(1-np.array(p))); lo=np.log(m1/(1-m1))
    ev=lambda t,th: min(th)-lo; ev.terminal=True; ev.direction=1
    s=solve_ivp(game.logit_field,(0,tmax),th0,method="LSODA",events=ev,rtol=1e-11,atol=1e-13)
    return s.t_events[0][0] if len(s.t_events[0]) else np.inf
print("kappa*/2 = %.3f"%(kap/2))
for eps in [1e-4,1e-5,1e-6,1e-7,1e-8]:
    gm=Game(Weight("power",gamma=0.25),6,2,1,0.5,1.0,0.35,2.3,Cshift=Rb-0.4+eps)
    a=T(gm,(0.4102285,0.55),40*kap/np.sqrt(eps)); b=T(gm,(zb,zb),40*kap/np.sqrt(eps))
    print("eps=%g  strong-stable start: sqrt(eps)T=%.3f   diagonal start at zbar: %.3f"%(eps,a*np.sqrt(eps),b*np.sqrt(eps)),flush=True)
