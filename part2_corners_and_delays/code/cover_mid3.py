"""Pass 5 of the Theorem 9.22 cover: the sharper corner condition (Kc**) of Proposition 9.18'' in place of (Kc*).
(Kc**) keeps the whole brackets of eq. (X):  X/gamma >= tau f3(Q3) + (1-2tau) f2(Q2) + tau f1(Q1) - |C| g rho^g (xy)^(g-1), with
  f3(Q) = Q^(g-2)[(1-g)rho + g(1+rho)Q],  f2(Q) = Q^(g-2)[(1-g)rho + g(1+rho-eta)Q],  f1(Q) = Q^(g-2)[(1-g)(rho-eta^2) + g(1+rho-2eta)Q].
f3 and f2 are decreasing in Q, so they are evaluated at the upper bounds Q3 <= rho x + r, Q2 <= Q3 + eta; tau f1 is bounded below
over Q1 in [eta(1-x), rho x + r + eta] by interval evaluation.  Scaled exactly as in Lemma 9.21 (x <= x1max 10^e).
piece 0 (x <= x^(0)): k3 > B (ratio argument, k3 the (1-g)rho part of the k=3 term) and LB - B > 0 at x^(0);
piece i: LB(x^(i)) - Bup_i > 0.   Floating-point code PROPOSES and checks with float intervals; cover_verify_mpfr_full.py proves."""
import math
import numpy as np
import cover_mid as CM
from cover_mid import I
import cover_mid2 as CM2

def kchain_full(box, ch, M=40):
    g, rho, eta, tau = (I(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = ch["p"], ch["alpha"], ch["sigma"], ch["ell"]; one = I(1.0); ellI = I(ell)
    Kmax = tau.pw(one / (one - g)); theta = I(sg) / (ellI * I(al))
    x1max = Kmax * I(sg) / ellI
    if not x1max.hi < 1: return False, "x1"
    th1p = theta.pw(one / I(p))
    base = g * rho.pw(g) * (I(sg) / ellI).pw(g - one)
    prev = None
    for i in range(M + 1):
        e = -8 + 8 * i / M
        te = I(10.0).pw(I(e)); r = th1p * I(10.0).pw(I(e) / I(p))
        if not r.hi < 1: return False, "r"
        Q3h = rho * x1max * te + r; Q2h = Q3h + eta
        Q1 = I((eta * (one - x1max * te)).lo, (Q3h + eta).hi)
        LB = (tau * Q3h.pw(g - 2) * ((one - g) * rho + g * (one + rho) * Q3h)
              + (one - 2 * tau) * Q2h.pw(g - 2) * ((one - g) * rho + g * (one + rho - eta) * Q2h)
              + tau * ((one - g) * (rho - eta * eta) * Q1.pw(g - 2) + g * (one + rho - 2 * eta) * Q1.pw(g - one)))
        if i == 0:
            B = base * te.pw(g - one) * (one - r).pw(g - one)
            k3 = tau * (one - g) * rho * Q3h.pw(g - 2)
            if not (k3.lo > B.hi and (LB - B).lo > 0): return False, "K0"
        else:
            B = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (LB - B).lo > 0: return False, "K%d" % i
        prev = te
    return True, "ok"

def check_box_full(box, ch, N=16, M=40):
    ok, why = CM.check_box(box, ch, N=N, M=1)        # side conditions, (Xs), (Gc_j); its old K chain is ignored
    if not ok and not (why.startswith("K") or why in ("q", "r")): return False, why
    return kchain_full(box, ch, M)

def _kmargin_full(g, rho, eta, tau, p, al, sg, ell, M):
    """float margin of (Kc**) at one parameter point (for ranking candidates only)"""
    Kmax = tau ** (1 / (1 - g)); th = sg / (ell * al); x1 = Kmax * sg / ell
    if x1 >= 1 or th >= 1: return -1
    base = g * rho ** g * (sg / ell) ** (g - 1); m = math.inf; prev = None
    for i in range(M + 1):
        e = -8 + 8 * i / M; te = 10 ** e; r = th ** (1 / p) * 10 ** (e / p)
        if r >= 1: return -1
        Q3 = rho * x1 * te + r; Q2 = Q3 + eta; lo, hi = eta * (1 - x1 * te), Q3 + eta
        f1 = min((1 - g) * (rho - eta * eta) * Q ** (g - 2) for Q in (lo, hi)) + min(g * (1 + rho - 2 * eta) * Q ** (g - 1) for Q in (lo, hi))
        LB = tau * Q3 ** (g - 2) * ((1 - g) * rho + g * (1 + rho) * Q3) + (1 - 2 * tau) * Q2 ** (g - 2) * ((1 - g) * rho + g * (1 + rho - eta) * Q2) + tau * f1
        B = base * (te if i == 0 else prev) ** (g - 1) * (1 - r) ** (g - 1)
        if i == 0:
            k3 = tau * (1 - g) * rho * Q3 ** (g - 2)
            m = min(m, (k3 - B) / k3)
        m = min(m, (LB - B) / abs(LB)); prev = te
    return m

def kmargin_vec(g, rho, eta, tau, P, AL, SG, ELL, M):
    """float margins of (Kc**) at one parameter point for many candidates at once (ranking only, not a proof)"""
    P, AL, SG, ELL = (np.asarray(v, float)[:, None] for v in (P, AL, SG, ELL))
    with np.errstate(all="ignore"):
        Kmax = tau ** (1 / (1 - g)); th = SG / (ELL * AL); x1 = Kmax * SG / ELL
        e = (-8 + 8 * np.arange(M + 1) / M)[None, :]; te = 10.0 ** e; r = th ** (1 / P) * 10.0 ** (e / P)
        Q3 = rho * x1 * te + r; Q2 = Q3 + eta; lo = eta * (1 - x1 * te); hi = Q3 + eta
        A = (1 - g) * (rho - eta * eta); Bc = g * (1 + rho - 2 * eta)
        f1 = np.minimum(A * lo ** (g - 2), A * hi ** (g - 2)) + np.minimum(Bc * lo ** (g - 1), Bc * hi ** (g - 1))
        LB = tau * Q3 ** (g - 2) * ((1 - g) * rho + g * (1 + rho) * Q3) + (1 - 2 * tau) * Q2 ** (g - 2) * ((1 - g) * rho + g * (1 + rho - eta) * Q2) + tau * f1
        base = g * rho ** g * (SG / ELL) ** (g - 1)
        prevte = np.concatenate([te[:, :1], te[:, :-1]], axis=1)
        B = base * prevte ** (g - 1) * (1 - r) ** (g - 1)
        k3 = tau * (1 - g) * rho * Q3[:, :1] ** (g - 2)
        m = np.minimum(((k3 - B[:, :1]) / k3)[:, 0], ((LB - B) / np.abs(LB)).min(axis=1))
        bad = (x1[:, 0] >= 1) | (th[:, 0] >= 1) | (r.max(axis=1) >= 1) | ~np.isfinite(m)
    m[bad] = -1
    return m

def choose3(box, N=16, M=40, top=6, tries=3):
    corners = [(gg, rr, ee, tt) for gg in box["g"] for rr in box["rho"] for ee in box["eta"] for tt in box["tau"]]
    c = tuple((v[0] + v[1]) / 2 for v in (box["g"], box["rho"], box["eta"], box["tau"]))
    R0 = min((1 - gg) * (rr - tt * ee * ee) + gg * (1 + rr - ee) for gg, rr, ee, tt in corners)
    if R0 <= 0: return []
    s0 = CM2.sig_min(box)
    if s0 is None: return []
    glo = box["g"][0]; pmax = (2 - glo) / (1 - glo)
    cap = 0.995 / ((1 + box["rho"][1]) * box["tau"][1] ** (1 / (1 - glo)))
    C = []
    for t in CM2.TP:
        p = 1 + (min(pmax, 40) - 1) * t
        if p >= pmax * (1 - 1e-9): continue
        am = min(CM._amax(*q, p, N) for q in corners + [c])
        amx = min(0.98 * am, cap)
        for af in CM2.AF:
            for sf in CM2.SF:
                for lf in CM2.LF:
                    al = af * amx; sg = sf * s0; ell = lf / (1 + box["rho"][1])
                    if sg / (ell * al) < 1: C.append((p, al, sg, ell))
    if not C: return []
    A = np.array(C)
    m = kmargin_vec(*c, A[:, 0], A[:, 1], A[:, 2], A[:, 3], M)
    idx = [i for i in np.argsort(-m)[:top] if m[i] > 0]
    if not idx: return []
    sub = A[idx]
    mg = np.min([kmargin_vec(*q, sub[:, 0], sub[:, 1], sub[:, 2], sub[:, 3], M) for q in corners], axis=0)
    order = [k for k in np.argsort(-mg) if mg[k] > 0][:tries]
    return [dict(p=float(sub[k, 0]), alpha=float(sub[k, 1]), sigma=float(sub[k, 2]), ell=float(sub[k, 3])) for k in order]

def certify(box, NM=((16, 40), (64, 160))):
    for N, M in NM:
        for ch in choose3(box, N, M):
            ok, why = check_box_full(box, ch, N=N, M=M)
            if ok:
                ch = dict(ch); ch["N"] = N; ch["M"] = M; ch["K"] = "full"
                return ch
    return None

def cover3(box, depth, maxdepth, stats, out):
    ch = certify(box, NM=((16, 40),) if depth < maxdepth else ((16, 40), (64, 160)))
    if ch is not None:
        stats["ok"] += 1; out.append((box, ch)); return
    if depth >= maxdepth:
        stats["fail"] += 1; stats["failboxes"].append((box, depth)); return
    rng = dict(g=0.9, rho=0.9, eta=0.95, tau=0.45)
    k = max(box, key=lambda kk: (box[kk][1] - box[kk][0]) / rng[kk])
    lo, hi = box[k]; m = (lo + hi) / 2
    for half in ((lo, m), (m, hi)):
        b = dict(box); b[k] = half
        if b["rho"][1] <= (1 - b["tau"][1]) * b["eta"][0]: stats["skipped"] += 1; continue
        cover3(b, depth + 1, maxdepth, stats, out)
