"""Pass 4 of the Theorem 9.22 cover: a wider search for the constants (p, alpha, sigma, ell), guided by
DIAG_COVER_LIMITS.md (sigma just above its minimum, alpha near its cap, ell below 0.999/(1+rho), small p),
and finer partitions (N, M) = (64, 160) as a fallback.  The certificate is still cover_mid.check_box (float
intervals), re-verified by cover_verify_mpfr.py, which reads N and M from the stored choice.
Floating-point code here only PROPOSES constants; it proves nothing."""
import numpy as np
import cover_mid as CM

SF = (1.003, 1.02, 1.1)
LF = (0.95, 0.85, 0.7, 0.999, 0.5)
AF = (1.0, 0.3, 0.03, 1e-3, 1e-4)
TP = np.geomspace(0.01, 0.95, 20)

def sig_min(box):
    """smallest sigma (to 1e-6 relative) with the INTERVAL form of (Xs) true on the whole box, as check_box tests it"""
    I = CM.I; g, rho, eta, tau = (I(*box[k]) for k in ("g", "rho", "eta", "tau")); one = I(1.0)
    R0 = (one - g) * (rho - tau * eta * eta) + g * (one + rho - eta)
    if not R0.lo > 0: return None
    ok = lambda sg: (g * rho.pw(g) * I(sg).pw(g - one)).hi < R0.lo
    lo, hi = 1e-12, 1.0
    while not ok(hi):
        hi *= 2
        if hi > 1e6: return None
    for _ in range(60):
        m = (lo * hi) ** 0.5
        if ok(m): hi = m
        else: lo = m
        if hi / lo < 1 + 1e-6: break
    return hi

def choose2(box, N=16, M=40, top=6, tries=3):
    corners = [(gg, rr, ee, tt) for gg in box["g"] for rr in box["rho"] for ee in box["eta"] for tt in box["tau"]]
    c = tuple((v[0] + v[1]) / 2 for v in (box["g"], box["rho"], box["eta"], box["tau"]))
    allp = corners + [c]
    R0 = min((1 - gg) * (rr - tt * ee * ee) + gg * (1 + rr - ee) for gg, rr, ee, tt in corners)
    if R0 <= 0: return []
    s0 = sig_min(box)
    if s0 is None: return []
    glo = box["g"][0]; pmax = (2 - glo) / (1 - glo)
    cap = 0.995 / ((1 + box["rho"][1]) * box["tau"][1] ** (1 / (1 - glo)))
    cands = []
    for t in TP:
        p = 1 + (min(pmax, 40) - 1) * t
        if p >= pmax * (1 - 1e-9): continue
        am = min(CM._amax(gg, rr, ee, tt, p, N) for gg, rr, ee, tt in allp)
        amx = min(0.98 * am, cap)
        for af in AF:
            al = af * amx
            for sf in SF:
                sg = sf * s0
                for lf in LF:
                    ell = lf / (1 + box["rho"][1])
                    if sg / (ell * al) >= 1: continue
                    m = CM._kmargin(*c, p, al, sg, ell, M)
                    if m > 0: cands.append((m, dict(p=float(p), alpha=float(al), sigma=float(sg), ell=float(ell))))
    cands.sort(key=lambda t: -t[0])
    good = []
    for m, ch in cands[:top]:
        mg = min(CM._kmargin(gg, rr, ee, tt, ch["p"], ch["alpha"], ch["sigma"], ch["ell"], M) for gg, rr, ee, tt in corners)
        if mg > 0: good.append((mg, ch))
    good.sort(key=lambda t: -t[0])
    return [ch for _, ch in good[:tries]]

def certify(box, NM=((16, 40), (64, 160))):
    for N, M in NM:
        for ch in choose2(box, N, M):
            ok, why = CM.check_box(box, ch, N=N, M=M)
            if ok:
                ch = dict(ch); ch["N"] = N; ch["M"] = M
                return ch
    return None

def cover2(box, depth, maxdepth, stats, out, fine_only_at_leaf=True):
    ch = certify(box, NM=((16, 40),) if (fine_only_at_leaf and depth < maxdepth) else ((16, 40), (64, 160)))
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
        cover2(b, depth + 1, maxdepth, stats, out, fine_only_at_leaf)
