"""Step 4: unscaled point checks.  At random admissible (g,rho,eta,tau) in random certified boxes and random
admissible C in (-tau,0), evaluate the ORIGINAL hypotheses of Thm 9.13 (thm:miduniform), with (Kc) replaced by
(Kc*) of Prop 9.18' (prop:Kcstar), in 50-digit mpmath, with a=|C|^{1/(1-g)} alpha, s=|C|^{1/(1-g)} sigma, and
the same p, ell, N, M; x^{(i)} = x1 10^{-8+8i/M}.  Also checks (Kc) itself (informational; not needed)."""
import numpy as np, mpmath as mp, sys, json
from collections import Counter
sys.path.insert(0, ".")
from run_sample import entry, A, pid, NAMES, OUT
mp.mp.dps = 50
def conds(g, rho, eta, tau, C, p, alpha, sigma, ell, N, M):
    fails = []; mins = {}
    def need(lhs, rhs, nm):        # lhs > rhs
        if not lhs > rhs: fails.append(nm)
        m = (lhs - rhs) / abs(rhs) if rhs != 0 else mp.inf
        key = nm.split("_")[0]; mins[key] = min(mins.get(key, mp.inf), m)
    k = abs(C); K = k ** (1 / (1 - g)); a = K * alpha; s = K * sigma; x1 = s / ell
    need(-C, 0, "C<0"); need(tau + C, 0, "C>-tau"); need(rho * (1 + C), (1 - tau) * eta, "adm")
    need(p, 1, "p>1"); need((2 - g) / (1 - g), p, "p<pmax")
    need(1 / (1 + rho), a, "a<1/(1+rho)"); need(1 / (1 + rho), ell, "ell<1/(1+rho)"); need(a, x1, "x1<a")
    um = rho / (1 + rho)
    d3 = lambda u: rho - (1 + rho) * u; d2 = lambda u: (rho - eta) - (1 + rho - eta) * u; d1 = lambda u: (rho - eta) - (1 + rho - 2 * eta) * u
    P_ = lambda v: max(v, 0)
    for j in range(1, N + 1):
        uj = um * j / N; ul = um * (j - 1) / N
        L = k * rho ** g * a ** (g - 1) * uj ** ((p - 1) * (g - 1)) * (1 - uj) ** g
        R = (1 - a * uj ** p) ** (g - 1) * (tau * P_(d3(ul)) + (tau * P_(max(d1(ul), d1(uj))) + (1 - 2 * tau) * P_(d2(ul))) * (uj / (uj + eta * (1 - uj))) ** (1 - g))
        need(L, R, "Gc_%d" % j)
    Qb = min(1, max(rho, 1 - 2 * (1 - eta) * mp.sqrt(s) + P_(1 + rho - 2 * eta) * s))
    need((1 - g) * (rho - tau * eta ** 2) * Qb ** (g - 2) + g * (1 + rho - eta) * Qb ** (g - 1), k * g * rho ** g * s ** (g - 1), "Xstar")
    r = lambda x: (x / a) ** (1 / p)
    r1 = r(x1); q1 = eta * (1 - x1) * (1 - r1)
    P = tau * ((1 - g) * P_(eta ** 2 - rho) * q1 ** (g - 2) + g * P_(2 * eta - 1 - rho) * q1 ** (g - 1))
    k3 = lambda x: tau * (1 - g) * rho * (rho * x + r(x)) ** (g - 2)
    k2 = lambda x: (1 - 2 * tau) * (1 - g) * rho * (rho * x + r(x) + eta) ** (g - 2)
    B = lambda x: k * g * rho ** g * (x * (1 - r(x))) ** (g - 1)
    xs = [x1 * mp.mpf(10) ** (mp.mpf(-8) + mp.mpf(8) * i / M) for i in range(M + 1)]
    need(k3(xs[0]), B(xs[0]), "Kcs0a"); need(k3(xs[0]) - B(xs[0]) + k2(xs[0]), P, "Kcs0b")
    for i in range(1, M + 1):
        need(k3(xs[i]) + k2(xs[i]), k * g * rho ** g * (xs[i - 1] * (1 - r(xs[i]))) ** (g - 1) + P, "Kcs_%d" % i)
    kc = (k3(x1) - B(x1)) > P            # plain (Kc), informational
    return fails, mins, kc
if __name__ == "__main__":
    rng = np.random.default_rng(2026)
    res = Counter(); allf = []; worst = {}; kc_ok = 0; n_done = 0; modes = Counter()
    plan = [("uniform", 300), ("C_near_0", 100), ("C_near_lower", 100)]
    for mode, n in plan:
        done = 0
        while done < n:
            kk = int(rng.integers(len(A))); box, ch, N, M = entry(kk)
            u = rng.random(4)
            g, rho, eta, tau = (mp.mpf(lo) + (mp.mpf(hi) - mp.mpf(lo)) * mp.mpf(float(x)) for (lo, hi), x in zip((box["g"], box["rho"], box["eta"], box["tau"]), u))
            if not rho > (1 - tau) * eta: continue
            Clo = max(-tau, (1 - tau) * eta / rho - 1)        # C must exceed this
            if mode == "uniform": C = Clo + (0 - Clo) * mp.mpf(float(rng.random()))
            elif mode == "C_near_0": C = -(-Clo) * mp.mpf(10) ** (-mp.mpf(float(rng.uniform(2, 12))))
            else: C = Clo * (1 - mp.mpf(10) ** (-mp.mpf(float(rng.uniform(2, 10)))))
            if not (Clo < C < 0): continue
            f, mins, kc = conds(g, rho, eta, tau, C, *(mp.mpf(float(ch[x])) for x in ("p", "alpha", "sigma", "ell")), N, M)
            done += 1; n_done += 1; kc_ok += kc; modes[(mode, "fail" if f else "pass")] += 1
            for kk2, v in mins.items(): worst[kk2] = min(worst.get(kk2, mp.inf), v)
            if f: allf.append(dict(idx=kk, pass_=NAMES[pid[kk]], mode=mode, g=float(g), rho=float(rho), eta=float(eta), tau=float(tau), C=mp.nstr(C, 20), failed=f[:5]))
    print("points", n_done, dict(modes))
    print("failures", len(allf)); [print("  ", x) for x in allf[:20]]
    print("smallest relative margin per condition family:", {k: mp.nstr(v, 4) for k, v in worst.items()})
    print("plain (Kc) also true at", kc_ok, "of", n_done, "points (informational)")
    json.dump(allf, open(OUT + "point_failures.json", "w"))
