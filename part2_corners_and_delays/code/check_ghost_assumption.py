"""Numerical check of Assumption 10.2 (a simple ghost) in the worked example of Section 10.
Worked example: gamma=1/4, rho=1/2, eta=1, tau=0.35; the numerical check of Section 10 uses m0=0.05, m1=0.95.
Assumption 10.2 asks for 0<m0<zbar<m1<1, R_tau(zbar) > R_tau(z) on [m0,1] minus {zbar}, and b=-R_tau''(zbar)/2 > 0.
R_tau is eq. (2.6), written out for power weighting. 40-digit mpmath arithmetic on a grid: evidence, not a proof.
Run: python check_ghost_assumption.py"""
import mpmath as mp

mp.mp.dps = 40
gam, rho, eta, tau = mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(1), mp.mpf("0.35")
m0, m1 = mp.mpf("0.05"), mp.mpf("0.95")
N, BAND = 20000, mp.mpf("1e-3")


def R(z):
    """Eq. (2.6): R_tau(z) = -(z^(1-2g)/rho^g) * sum_k a_k Q_k^(g-1) d_x Q_k at x=y=z."""
    q3 = rho * z * z + (1 - z) ** 2
    q2 = q3 + eta * (1 - z) * z
    q1 = q2 + eta * z * (1 - z)
    d1 = (rho + 1 - 2 * eta) * z + eta - 1
    d2 = (rho + 1 - eta) * z - 1
    d3 = (rho + 1) * z - 1
    s = tau * q1 ** (gam - 1) * d1 + (1 - 2 * tau) * q2 ** (gam - 1) * d2 + tau * q3 ** (gam - 1) * d3
    return -(z ** (1 - 2 * gam) / rho ** gam) * s


zbar = mp.findroot(lambda z: mp.diff(R, z), mp.mpf("0.48"))
Cstar = R(zbar)
b = -mp.diff(R, zbar, 2) / 2
print(f"zbar = {mp.nstr(zbar, 10)}, C* = {mp.nstr(Cstar, 10)}, b = {mp.nstr(b, 10)}, R_tau(1) = {mp.nstr(R(mp.mpf(1)), 10)}")
print(f"ordering 0 < m0 < zbar < m1 < 1: {0 < m0 < zbar < m1 < 1};  b > 0: {b > 0}")

grid = [m0 + (1 - m0) * k / N for k in range(N + 1)]
away = [z for z in grid if abs(z - zbar) > BAND]
near = [z for z in grid if abs(z - zbar) <= BAND]
worst = max(away, key=R)
print(f"{len(grid)} grid points on [m0,1]; {len(away)} with |z - zbar| > {BAND}:")
print(f"  max R_tau there = {mp.nstr(R(worst), 12)} at z = {mp.nstr(worst, 8)};  below C*: {R(worst) < Cstar}")
curv = max(mp.diff(R, z, 2) for z in near + [zbar - BAND, zbar + BAND])
print(f"  {len(near)} grid points within {BAND} of zbar: max R_tau'' there = {mp.nstr(curv, 8)} (< 0: {curv < 0})")
ok = (0 < m0 < zbar < m1 < 1) and b > 0 and R(worst) < Cstar and curv < 0
print("Assumption 10.2 holds numerically on this grid:", ok)
