"""Load the union and the per-pass files once; check the union is the concatenation; save compact arrays."""
import json, numpy as np, sys, time
L = "../../part2_corners_and_delays/logs/"
OUT = "./"
t0 = time.time()
U = json.load(open(L + "cover_union_r4.json"))
keys = list(U.keys()); print("union keys", keys)
U = U["certified"]; print("union entries", len(U), "%.0fs" % (time.time() - t0))
passes = [("main", "cover_run_main.json"), ("r1", "cover_refine_r1.json"), ("r2", "cover_refine_r2.json"),
          ("r3", "cover_refine_r3.json"), ("r4", "cover_refine_r4.json")]
def row(e):
    b, c = e
    return [b["g"][0], b["g"][1], b["rho"][0], b["rho"][1], b["eta"][0], b["eta"][1], b["tau"][0], b["tau"][1],
            c["p"], c["alpha"], c["sigma"], c["ell"], c.get("N", -1), c.get("M", -1)]
pid = []; off = 0; mism = 0; extra_keys = set(); failed_counts = {}
for k, (nm, fn) in enumerate(passes):
    d = json.load(open(L + fn)); c = d.get("certified", d.get("ok"))
    failed_counts[nm] = len(d.get("failed", []))
    for i, e in enumerate(c):
        if off + i >= len(U) or U[off + i] != e: mism += 1
        extra_keys |= set(e[1].keys())
    print(nm, "certified", len(c), "failed", failed_counts[nm], "%.0fs" % (time.time() - t0), flush=True)
    pid += [k] * len(c); off += len(c)
    del d, c
print("concatenation length", off, "union", len(U), "entry mismatches", mism, "choice keys", extra_keys)
A = np.array([row(e) for e in U], dtype=np.float64)
np.savez(OUT + "union_arrays.npz", A=A, pid=np.array(pid, dtype=np.int8))
json.dump(failed_counts, open(OUT + "failed_counts.json", "w"))
print("saved", A.shape)
