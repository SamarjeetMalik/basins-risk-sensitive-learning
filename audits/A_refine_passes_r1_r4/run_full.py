"""Run the independent checker on EVERY box of the union (not just a sample), plus extra controls aimed at the
p<pmax and (Kc*) code paths."""
import numpy as np, json, time, sys
from multiprocessing import Pool
from collections import Counter
sys.path.insert(0, ".")
import indep_check as IC
from run_sample import entry, A, pid, NAMES, OUT
def job(arg):
    k, ctl = arg
    box, ch, N, M = entry(k)
    if ctl == "p_at_pmax": ch["p"] = (1 + 1 / (1 - box["g"][0])) * (1 + 1e-9)
    elif ctl == "theta_near_1": ch["alpha"] = ch["sigma"] / (ch["ell"] * 0.9999)
    elif ctl == "box_g_up": box["g"] = (box["g"][0], min(0.95, box["g"][1] + 4 * (box["g"][1] - box["g"][0])))
    st, why, mm = IC.check_box(box, ch, N, M)
    return k, ctl, st, why, (mm[1], mm[2], mm[3]) if mm else None
if __name__ == "__main__":
    rng = np.random.default_rng(11)
    cb = rng.choice(len(A), 100, replace=False)
    jobs = [(int(k), c) for k in cb for c in ("p_at_pmax", "theta_near_1", "box_g_up")]
    with Pool(10) as P:
        cres = P.map(job, jobs)
    for c in ("p_at_pmax", "theta_near_1", "box_g_up"):
        print("control", c, dict(Counter(r[2] for r in cres if r[1] == c)), Counter(r[3].split("_")[0] for r in cres if r[1] == c).most_common(4), flush=True)
    t0 = time.time(); bad = []; cnt = Counter(); worst = []
    with Pool(10) as P:
        for n, (k, ctl, st, why, mm) in enumerate(P.imap_unordered(job, ((k, None) for k in range(len(A))), chunksize=64)):
            cnt[(NAMES[pid[k]], int(A[k, 12]), st)] += 1
            if st != "proved": bad.append((k, NAMES[pid[k]], st, why))
            else: worst.append((mm[2], mm[1], k))
            if n % 50000 == 0: print(n, "%.0fs" % (time.time() - t0), "not proved so far", len(bad), flush=True)
    print("FULL RUN", sum(cnt.values()), "boxes; by (pass, stored N, status):")
    for key in sorted(cnt): print("  ", key, cnt[key])
    print("not proved:", len(bad), bad[:50])
    worst.sort(); print("10 smallest relative margins among Xs/Gc/Kc* conditions:", worst[:10])
    hist = Counter(int(np.floor(np.log10(max(w[0], 1e-30)))) for w in worst)
    print("decade histogram of smallest Xs/Gc/Kc* margin per box:", sorted(hist.items()))
    json.dump(dict(bad=bad, counts={str(k): v for k, v in cnt.items()}), open(OUT + "full_results.json", "w"))
    print("time %.0fs" % (time.time() - t0))
