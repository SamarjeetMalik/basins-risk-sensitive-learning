"""Open problem 2': C<-tau with drained set S = {x <= q0 + a u^p} (u=1-y), its mirror, and (0,ell]^2.
Sufficient conditions (all evaluated at piece endpoints, worst case):
 (A_j) on [ul,uh] (partition of [0,um], um = rho/(1+rho)), with xh = q0 + a uh^p:
     K12 = (tau max(d1(ul),d1(uh))^+ + (1-2tau) d2(ul)^+) ((1-xh)(eta+(1-eta)ul))^(g-1)
     bound1: |C+tau| rho^g xh^(g-1) (1-uh)^g > K12
     bound2 (ul>0): |C| rho^g xh^(g-1) (1-uh)^g > tau d3(ul)^+ ((1-xh) ul)^(g-1) + K12
     need bound1 or bound2.
 (X*) at s (as in Thm 9.9).
 (KS_i) shifted cusp on [xl,xh] (partition of [q0, x1], x1 = s/ell, only if x1 > q0), r(x) = ((x-q0)/a)^(1/p):
     k3 = tau(1-g)rho(rho xh + r(xh))^(g-2), k2 = (1-2tau)(1-g)rho(rho xh + r(xh) + eta)^(g-2)
     Bup = |C| g rho^g (xl (1-r(xh)))^(g-1),  P = tau[(1-g)(eta^2-rho)^+ q^(g-2) + g(2eta-1-rho)^+ q^(g-1)], q = eta(1-x1)(1-r(x1))
     need k3 + k2 > Bup + P  and r(xh) < 1.
 side: q0 > 0, q0 + a < 1/(1+rho), ell < 1/(1+rho), 1 < p.
Hypotheses (Thm 9.4): C < -tau, rho(1+C) > (1-tau) eta, eta > 0."""
import numpy as np
from uniform_mid import Xs

def qstar(g, rho, eta, tau, C):
    Th = -rho ** g * (C + tau) / ((1 - tau) * (rho - eta))
    return eta / (Th ** (-1 / (1 - g)) - rho + eta)

def A_ok(q0, a, p, g, rho, eta, tau, C, N=32):
    um = rho / (1 + rho); us = np.linspace(0, um, N + 1)
    d3 = lambda u: rho - (1 + rho) * u; d2 = lambda u: (rho - eta) - (1 + rho - eta) * u; d1 = lambda u: (rho - eta) - (1 + rho - 2 * eta) * u
    for ul, uh in zip(us[:-1], us[1:]):
        xh = q0 + a * uh ** p
        if xh >= 1: return False
        K12 = (tau * max(0, d1(ul), d1(uh)) + (1 - 2 * tau) * max(0, d2(ul))) * ((1 - xh) * (eta + (1 - eta) * ul)) ** (g - 1)
        L1 = abs(C + tau) * rho ** g * xh ** (g - 1) * (1 - uh) ** g
        if L1 > K12: continue
        if ul > 0:
            L2 = abs(C) * rho ** g * xh ** (g - 1) * (1 - uh) ** g
            if L2 > tau * max(0, d3(ul)) * ((1 - xh) * ul) ** (g - 1) + K12: continue
        return False
    return True

def KS_ok(q0, a, p, s, ell, g, rho, eta, tau, C, M=60):
    x1 = s / ell
    if x1 <= q0: return True
    r = lambda x: ((x - q0) / a) ** (1 / p)
    if r(x1) >= 1: return False
    q = eta * (1 - x1) * (1 - r(x1)); P = tau * ((1 - g) * max(0, eta * eta - rho) * q ** (g - 2) + g * max(0, 2 * eta - 1 - rho) * q ** (g - 1))
    xs = q0 + (x1 - q0) * np.concatenate([[0], np.geomspace(1e-10, 1, M)])
    for xl, xh in zip(xs[:-1], xs[1:]):
        rh = r(xh)
        k3 = tau * (1 - g) * rho * (rho * xh + rh) ** (g - 2); k2 = (1 - 2 * tau) * (1 - g) * rho * (rho * xh + rh + eta) ** (g - 2)
        Bup = abs(C) * g * rho ** g * (xl * (1 - rh)) ** (g - 1)
        if not k3 + k2 > Bup + P: return False
    return True

def hyp(g, rho, eta, tau, C):
    return C < -tau and eta > 0 and rho * (1 + C) > (1 - tau) * eta

def find_sc(g, rho, eta, tau, C):
    qs = qstar(g, rho, eta, tau, C)
    ell = 0.9999 / (1 + rho)
    smin = None
    for s in np.geomspace(1e-16, 0.5, 600):
        if Xs(s, g, rho, eta, tau, C): smin = s * 1.000001; break
    if smin is None: return None
    pmax = (2 - g) / (1 - g)
    for f in (0.5, 0.8, 0.2, 0.95):
        q0 = f * qs
        for p in [1.1, 1.25, 1.5, 2, 3, 4, 6, 10]:
            if p >= pmax: continue
            amax_side = 1 / (1 + rho) * 0.9999 - q0
            if amax_side <= 0: continue
            # largest a with (A): bisection in log a
            lo, hi = -40.0, np.log(amax_side)
            if not A_ok(q0, np.exp(lo), p, g, rho, eta, tau, C): continue
            if A_ok(q0, np.exp(hi), p, g, rho, eta, tau, C): lo = hi
            else:
                for _ in range(60):
                    m = (lo + hi) / 2
                    if A_ok(q0, np.exp(m), p, g, rho, eta, tau, C): lo = m
                    else: hi = m
            a = np.exp(lo) * (1 - 1e-6)
            if KS_ok(q0, a, p, smin, ell, g, rho, eta, tau, C): return dict(q0=q0, a=a, p=p, s=smin, ell=ell, qstar=qs)
    return None

if __name__ == "__main__":
    from uniform_negC import window
    rng = np.random.default_rng(0); tot = old = new = 0; A = []
    for _ in range(40000):
        g = rng.uniform(0.05, 0.95); rho = rng.uniform(0.05, 0.99); eta = rng.uniform(0.01, 1); tau = rng.uniform(0, 0.5)
        Cmin = -1 + (1 - tau) * eta / rho
        if Cmin >= -tau: continue
        C = rng.uniform(Cmin, -tau)
        if not hyp(g, rho, eta, tau, C): continue
        tot += 1
        o = window(g, rho, eta, tau, C, 600) is not None
        n = find_sc(g, rho, eta, tau, C) is not None
        old += o; new += n; A.append((g, rho, eta, tau, C, o, n, (C + tau) / (Cmin + tau)))
        if tot >= 6000: break
    A = np.array(A, float)
    print("admissible", tot, "Thm 9.9 (hyperbola) %.3f" % A[:, 5].mean(), "strip+cusp %.3f" % A[:, 6].mean(), "either %.3f" % np.maximum(A[:, 5], A[:, 6]).mean())
    bins = np.linspace(0, 1, 6); idx = np.digitize(A[:, 7], bins)
    print("C position (0 = at -tau, 1 = lower end): old->new", ["%.1f:%.2f->%.2f" % (bins[i - 1], A[idx == i, 5].mean(), A[idx == i, 6].mean()) for i in range(1, 6) if (idx == i).any()])
    for name, col in [("gamma", 0), ("rho", 1), ("eta", 2), ("tau", 3)]:
        bb = np.linspace(A[:, col].min(), A[:, col].max(), 6); ii = np.digitize(A[:, col], bb)
        print(name, ["%.2f:%.2f" % (bb[i - 1], np.maximum(A[ii == i, 5], A[ii == i, 6]).mean()) for i in range(1, 6) if (ii == i).any()])
    np.save("../logs/strip_cusp_sample.npy", A)
