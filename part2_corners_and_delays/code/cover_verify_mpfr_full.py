"""Proof-grade re-verification (MPFR, 80 bits, directed rounding) of boxes certified with the sharper corner condition
(Kc**) of Proposition 9.18'' (choice flag "K": "full", pass 5).  Side conditions, (Xs) and (Gc_j) are checked by
cover_verify_mpfr.check unchanged (its old (Kc*) chain is ignored); the (Kc**) chain is re-implemented below with the
same interval class J.  Boxes without the flag are checked by cover_verify_mpfr.check exactly as before.
Usage: python cover_verify_mpfr_full.py <certified json>"""
import json, sys, time
from multiprocessing import Pool
import cover_verify_mpfr as V
from cover_verify_mpfr import J

def kchain_full(box, ch, M):
    g, rho, eta, tau = (J(*box[k]) for k in ("g", "rho", "eta", "tau"))
    p, al, sg, ell = J(ch["p"]), J(ch["alpha"]), J(ch["sigma"]), J(ch["ell"])
    one = J(1); two = J(2)
    Kmax = tau.pw(one / (one - g)); theta = sg / (ell * al)
    x1max = Kmax * sg / ell
    if not x1max.hi < 1: return False, "x1"
    th1p = theta.pw(one / p)
    base = g * rho.pw(g) * (sg / ell).pw(g - one)
    prev = None
    for i in range(M + 1):
        e = J(-8) + J(8 * i) / J(M)
        te = J(10).pw(e); r = th1p * J(10).pw(e / p)
        if not r.hi < 1: return False, "r"
        Q3h = rho * x1max * te + r; Q2h = Q3h + eta
        q1lo = eta * (one - x1max * te)
        if not q1lo.lo > 0: return False, "q1"
        Q1 = J.__new__(J); Q1.lo = q1lo.lo; Q1.hi = (Q3h + eta).hi
        LB = (tau * Q3h.pw(g - two) * ((one - g) * rho + g * (one + rho) * Q3h)
              + (one - two * tau) * Q2h.pw(g - two) * ((one - g) * rho + g * (one + rho - eta) * Q2h)
              + tau * ((one - g) * (rho - eta * eta) * Q1.pw(g - two) + g * (one + rho - two * eta) * Q1.pw(g - one)))
        if i == 0:
            B = base * te.pw(g - one) * (one - r).pw(g - one)
            k3 = tau * (one - g) * rho * Q3h.pw(g - two)
            if not (k3.lo > B.hi and (LB - B).lo > 0): return False, "K0"
        else:
            B = base * prev.pw(g - one) * (one - r).pw(g - one)
            if not (LB - B).lo > 0: return False, "K%d" % i
        prev = te
    return True, "ok"

def check(box, ch, N=16, M=40, full=None):
    full = ch.get("K") == "full" if full is None else full
    if not full: return V.check(box, ch, N=N, M=M)
    # SOUNDNESS depends on the order of checks in cover_verify_mpfr.check: p, ell, alpha size, theta, Xs and every Gc_j
    # are checked BEFORE q, r and the K chain, so a failure reason 'K*', 'q' or 'r' means all non-K conditions passed.
    # kchain_full re-checks x1max < 1, r < 1 and Q^- > 0 itself.  If cover_verify_mpfr.check is ever reordered, revisit this.
    ok, why = V.check(box, ch, N=N, M=1)
    if not ok and not (why.startswith("K") or why in ("q", "r")): return False, why
    return kchain_full(box, ch, M)

def work(item):
    box, ch = item
    ok, why = check(box, ch, N=int(ch.get("N", 16)), M=int(ch.get("M", 40)))
    return ok, why, box
if __name__ == "__main__":
    src = sys.argv[1]; d = json.load(open(src)); items = d.get("certified", d.get("ok", []))
    t0 = time.time(); bad = []
    with Pool(10) as P:
        for k, (ok, why, box) in enumerate(P.imap_unordered(work, items, chunksize=16)):
            if not ok: bad.append((box, why))
            if k % 2000 == 0: print(k, len(items), "%.0fs" % (time.time() - t0), "not re-verified so far", len(bad), flush=True)
    print("DONE", src, "boxes", len(items), "re-verified with MPFR", len(items) - len(bad), "failed", len(bad), "time %.0fs" % (time.time() - t0))
    json.dump(bad, open(src.replace(".json", "_mpfr_failed.json"), "w"))
