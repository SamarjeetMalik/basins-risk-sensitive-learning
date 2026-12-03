"""Audit A_prop_Kcfull, item 4: independent pointwise test of X/gamma >= L(x) - B(x) (Prop. prop:Kcfull).
X is the mixed partial d^2U/dxdy of U = C rho^g (xy)^g + tau Q1^g + (1-2tau) Q2^g + tau Q3^g, computed by mpmath.diff
(central differences at high working precision), NOT from eq. (X).  L and B are coded from the text of the proposition.
Single process."""
import random, sys
import mpmath as mp

mp.mp.dps = 60

def Qs(x, y, rho, eta):
    Q3 = rho * x * y + (1 - x) * (1 - y)
    Q2 = Q3 + eta * (1 - x) * y
    Q1 = Q2 + eta * x * (1 - y)
    return Q1, Q2, Q3

def U(x, y, g, rho, eta, tau, C):
    Q1, Q2, Q3 = Qs(x, y, rho, eta)
    return C * rho**g * (x * y)**g + tau * Q1**g + (1 - 2 * tau) * Q2**g + tau * Q3**g

def Xnum(x, y, g, rho, eta, tau, C):
    m = min(x, 1 - y, y, 1 - x)
    extra = int(-2 * mp.log10(m)) + 40
    with mp.workdps(60 + extra):
        h = m * mp.mpf('1e-15')
        f = lambda a, b: U(a, b, g, rho, eta, tau, C)
        v = (f(x + h, y + h) - f(x + h, y - h) - f(x - h, y + h) + f(x - h, y - h)) / (4 * h * h)
    return +v

def LB(x, g, rho, eta, tau, C, a, p):
    r = (x / a) ** (1 / p)
    f3 = lambda Q: Q**(g - 2) * ((1 - g) * rho + g * (1 + rho) * Q)
    f2 = lambda Q: Q**(g - 2) * ((1 - g) * rho + g * (1 + rho - eta) * Q)
    t1 = lambda Q: (1 - g) * (rho - eta**2) * Q**(g - 2)
    t2 = lambda Q: g * (1 + rho - 2 * eta) * Q**(g - 1)
    Qm, Qp = eta * (1 - x), rho * x + r + eta
    f1u = min(t1(Qm), t1(Qp)) + min(t2(Qm), t2(Qp))
    L = tau * f3(rho * x + r) + (1 - 2 * tau) * f2(rho * x + r + eta) + tau * f1u
    B = abs(C) * g * rho**g * (x * (1 - r))**(g - 1)
    return L, B, r

def sample(rng, mode):
    g = mp.mpf(rng.uniform(0.1, 0.9)); rho = mp.mpf(rng.uniform(0.05, 0.99)); eta = mp.mpf(rng.uniform(0.01, 1.0))
    tau = mp.mpf(rng.uniform(0.01, 0.5))
    if mode == 1: g = mp.mpf(rng.choice([0.1, 0.9]) + rng.uniform(-1e-3, 1e-3))
    if mode == 2: eta = mp.mpf(1 - 10**rng.uniform(-12, -2))
    if mode == 3: tau = mp.mpf(0.5 - 10**rng.uniform(-12, -2))
    if mode == 4: eta = mp.mpf(1); tau = mp.mpf('0.5')
    C = -tau * mp.mpf(rng.uniform(1e-6, 1))
    pmax = (2 - g) / (1 - g); p = 1 + (pmax - 1) * mp.mpf(rng.uniform(0.01, 0.99))
    a = mp.mpf(rng.uniform(0.01, 0.999)) / (1 + rho)
    x = a * mp.mpf(10) ** rng.uniform(-12, -0.01) if mode in (5, 6) else a * mp.mpf(rng.uniform(0.001, 0.999))
    r = (x / a) ** (1 / p)
    if mode == 6:
        u = r * (1 - mp.mpf(10) ** rng.uniform(-15, -3))   # u very close to r(x)
    else:
        u = r * mp.mpf(rng.uniform(0.0, 1.0)) ** 3 + r * mp.mpf('1e-30')
        if rng.random() < 0.3: u = r * (1 - mp.mpf(10) ** rng.uniform(-10, -1))
    return g, rho, eta, tau, C, p, a, x, u

def main(n=2400, seed=1):
    rng = random.Random(seed)
    worst = (mp.inf, None); fails = []
    cnt = 0
    for k in range(n):
        mode = k % 7
        g, rho, eta, tau, C, p, a, x, u = sample(rng, mode)
        L, B, r = LB(x, g, rho, eta, tau, C, a, p)
        bound = L - B
        for orient in (0, 1):
            X = Xnum(x, 1 - u, g, rho, eta, tau, C) if orient == 0 else Xnum(1 - u, x, g, rho, eta, tau, C)
            lhs = X / g
            gap = (lhs - bound) / (abs(lhs) + abs(bound))
            cnt += 1
            if gap < worst[0]: worst = (gap, (mode, orient, float(g), float(rho), float(eta), float(tau), float(C), float(p), float(a), float(x), float(u / r)))
            if lhs < bound: fails.append((float(lhs), float(bound), mode, orient, float(g), float(rho), float(eta), float(tau), float(x), float(u / r)))
    print("evaluations", cnt, "failures", len(fails))
    print("smallest relative gap (lhs-bound)/(|lhs|+|bound|) = %.3e at" % worst[0], worst[1])
    for f in fails[:10]: print("FAIL", f)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2400)
