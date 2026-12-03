"""Step 2: run the independent checker on a stratified sample of union boxes, plus deliberate-error controls."""
import numpy as np, json, time, sys
from multiprocessing import Pool
sys.path.insert(0, ".")
import indep_check as IC
OUT = "./"
Z = np.load(OUT + "union_arrays.npz"); A = Z["A"]; pid = Z["pid"]
NAMES = ["main", "r1", "r2", "r3", "r4"]
def entry(k):
    a = A[k]
    box = dict(g=(a[0], a[1]), rho=(a[2], a[3]), eta=(a[4], a[5]), tau=(a[6], a[7]))
    ch = dict(p=a[8], alpha=a[9], sigma=a[10], ell=a[11])
    N = int(a[12]) if a[12] > 0 else 16; M = int(a[13]) if a[13] > 0 else 40
    return box, ch, N, M
def job(arg):
    k, ctl = arg
    box, ch, N, M = entry(k)
    if ctl == "alpha": ch["alpha"] *= 1e3
    elif ctl == "sigma": ch["sigma"] *= 1e-3
    elif ctl == "p1": ch["p"] = 1.0
    t = time.time(); st, why, mm = IC.check_box(box, ch, N, M)
    return k, ctl, st, why, mm, time.time() - t
if __name__ == "__main__":
    rng = np.random.default_rng(7)
    Nc = A[:, 12]
    strata = {"main": np.flatnonzero(pid == 0), "r1": np.flatnonzero(pid == 1), "r2": np.flatnonzero(pid == 2),
              "r3": np.flatnonzero(pid == 3), "r4_N16": np.flatnonzero((pid == 4) & (Nc == 16)),
              "r4_N64": np.flatnonzero((pid == 4) & (Nc == 64))}
    size = {"main": 300, "r1": 300, "r2": 300, "r3": 300, "r4_N16": 400, "r4_N64": 600}
    print({k: len(v) for k, v in strata.items()}, "other N in r4:", int(((pid == 4) & (Nc != 16) & (Nc != 64)).sum()),
          "N present before r4:", int(((pid < 4) & (Nc > 0)).sum()))
    samp = {k: rng.choice(v, size[k], replace=False) for k, v in strata.items()}
    # adversarial extremes: boxes closest to the side conditions (computed in float, selection only)
    g0 = A[:, 0]; pm = 1 + 1 / (1 - g0); prat = (A[:, 8] - 1) / (pm - 1)
    Kmax = A[:, 7] ** (1 / (1 - A[:, 1])); asz = A[:, 9] * Kmax * (1 + A[:, 3]); th = A[:, 10] / (A[:, 11] * A[:, 9])
    ext = np.unique(np.r_[np.argsort(-prat)[:40], np.argsort(-asz)[:40], np.argsort(-th)[:40], np.argsort(-A[:, 11] * (1 + A[:, 3]))[:20],
                          np.argsort(-A[:, 1])[:20], np.argsort(A[:, 4])[:10]])
    samp["extreme"] = ext
    jobs = [(int(k), None) for v in samp.values() for k in v]
    ctl_boxes = np.r_[rng.choice(strata["r4_N64"], 40, replace=False), rng.choice(strata["r4_N16"], 20, replace=False),
                      rng.choice(np.flatnonzero(pid < 4), 40, replace=False)]
    jobs += [(int(k), c) for k in ctl_boxes for c in ("alpha", "sigma", "p1")]
    t0 = time.time(); res = []
    with Pool(10) as P:
        for n, r in enumerate(P.imap_unordered(job, jobs, chunksize=2)):
            res.append(r)
            if n % 500 == 0: print(n, len(jobs), "%.0fs" % (time.time() - t0), flush=True)
    lab = {}
    for k, v in samp.items():
        for x in v: lab.setdefault(int(x), k)
    out = {"sample": [], "controls": []}
    for k, ctl, st, why, mm, dt in res:
        rec = dict(idx=k, pass_=NAMES[pid[k]], stratum=lab.get(k), N=int(entry(k)[2]), M=int(entry(k)[3]), status=st, why=why,
                   min_margin=(mm[0], mm[1]) if mm else None, sec=round(dt, 2))
        (out["controls"] if ctl else out["sample"]).append(dict(rec, control=ctl) if ctl else rec)
    json.dump(out, open(OUT + "sample_results.json", "w"), indent=0)
    from collections import Counter
    print("SAMPLE total", len(out["sample"]))
    for s in list(samp.keys()):
        c = Counter(r["status"] for r in out["sample"] if r["stratum"] == s)
        print("  stratum", s, dict(c))
    print("  by pass:", {p: dict(Counter(r["status"] for r in out["sample"] if r["pass_"] == p)) for p in NAMES})
    print("  by N:", {n: dict(Counter(r["status"] for r in out["sample"] if r["N"] == n)) for n in (16, 64)})
    bad = [r for r in out["sample"] if r["status"] != "proved"]
    print("  not proved:", bad[:20])
    mins = sorted((r["min_margin"][1], r["min_margin"][0], r["idx"]) for r in out["sample"] if r["min_margin"])
    print("  smallest relative margins:", mins[:10])
    print("CONTROLS")
    for c in ("alpha", "sigma", "p1"):
        cc = Counter(r["status"] for r in out["controls"] if r["control"] == c)
        print("  ", c, dict(cc), Counter(r["why"].split("(")[0].split("_")[0] for r in out["controls"] if r["control"] == c).most_common(4))
    print("time %.0fs" % (time.time() - t0))
