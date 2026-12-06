"""Companion to half_delay.py for supplementary Figure S2: the three delay classes at the same epsilons.
Same model, integrator and exit rule (min p >= m1 = 0.95) as half_delay.py.  Starts:
  (0.05, 0.05)  diagonal, below zbar: tangential (s = 0), full delay kappa* (Theorem 10.3 / 10.5(d));
  (zbar, zbar)  the centre of the ghost: half delay (Theorem 10.7);
  (0.4102285, 0.55)  within 1e-7 of the curve of non-tangential starts but on its tangential side (its eps = 0 orbit meets the
                     diagonal about 1.8e-8 below zbar; see code/figures/figures_new.out): near kappa*/2 for these eps, limit kappa*;
  (0.5, 0.5)    diagonal, above zbar: converges to (1,1) at eps = 0, so sqrt(eps) T -> 0 (Theorem 10.5(b)).
Numerical evidence only."""
import numpy as np
from scipy.integrate import solve_ivp
from model import Weight, Game
from check_model import zb, Rb, kap
# check_model finds zbar by minimize_scalar (0.47975925, about 5e-8 low).  Use the 30-digit value instead:
# the root of R_tau' found by mpmath in code/figures/figures_basins.py touch_values() (0.4797593009364421).
ZB_EXACT = 0.4797593009364421
m1 = 0.95
def T(game, p, tmax):
    th0 = np.log(np.array(p)/(1-np.array(p))); lo = np.log(m1/(1-m1))
    ev = lambda t, th: min(th)-lo; ev.terminal = True; ev.direction = 1
    s = solve_ivp(game.logit_field, (0, tmax), th0, method="LSODA", events=ev, rtol=1e-11, atol=1e-13)
    return s.t_events[0][0] if len(s.t_events[0]) else np.inf
starts = [("diag_low", (0.05, 0.05)), ("centre", (ZB_EXACT, ZB_EXACT)), ("nearcurve", (0.4102285, 0.55)), ("diag_high", (0.5, 0.5))]
print("NOTE: the zbar, supR, R'' and kappa* lines above come from check_model, which finds zbar by minimize_scalar (about 5.3e-8 low).\n"
      "      kappa* from the 30-digit zbar (mpmath, 40 digits) is 115.3844618, so the difference is about 1e-7; the centre start below uses the 30-digit zbar.")
print("kappa* = %.4f  kappa*/2 = %.4f  zbar (minimize_scalar, NOT used for the centre) = %.10f  zbar used for the centre = %.10f" % (kap, kap/2, zb, ZB_EXACT))
for eps in [1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8]:
    gm = Game(Weight("power", gamma=0.25), 6, 2, 1, 0.5, 1.0, 0.35, 2.3, Cshift=Rb-0.4+eps)
    vals = [T(gm, p, 40*kap/np.sqrt(eps))*np.sqrt(eps) for _, p in starts]
    print("eps=%g  " % eps + "  ".join("%s=%.6f" % (n, v) for (n, _), v in zip(starts, vals)), flush=True)
