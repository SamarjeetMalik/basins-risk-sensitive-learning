# limit C -> 0+ then (x,y) -> (0,0): X/(S gamma) -> kappa (rho - tau eta^2) + gamma (1 + rho - eta), over saddle-type points with F_R -> 0+ (F = 0 <=> boundary).  Where is the minimum?
import numpy as np
from mpmath import mp, mpf
from scipy.optimize import brentq
src = open('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/attack/attack.py').read(); exec(src[src.index('def core'):src.index('D = 1.3')])
for g in (.08, .1, .12):
    for eta in (.109, .11, .2, .5, .9, 1.0):
        best = (9,)
        for t in (np.linspace(.3, .5, 21) if eta < 1 else np.linspace(.4, .5, 41)):
            dl = np.concatenate([np.linspace(1e-3, .7, 3000)])
            # largest F over s must reach 0 at a saddle: scan rho, find points with |F| crossing 0 and T >= 0
            for om in np.linspace(.2, .999999, 200)*t:
                rho = om*eta*eta; F, T = core(g, t, eta, rho, 1-dl, dl); i = np.where((F[:-1]*F[1:] <= 0) & (T[:-1] >= 0))[0]
                if len(i): v = (1-g)*(rho-t*eta*eta)+g*(1+rho-eta); best = min(best, (v, t, rho, om, 1-dl[i[0]]))
        print('gamma', g, 'eta', eta, 'smallest limit (value, tau, rho, omega, s):', [round(float(q), 5) for q in best])
