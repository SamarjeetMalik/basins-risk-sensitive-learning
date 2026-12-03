"""Run the independent (Kc**) re-verifier reverify_t5.check on EVERY box of a certified file, in parallel.
Usage: python reverify_full.py <json> [procs=10]"""
import json, sys, time
from multiprocessing import Pool
import reverify_t5 as R
def work(item):
    b, ch = item
    try: ok = R.check(b, ch)
    except Exception as e: ok = ("error", repr(e))
    return ok, b
if __name__ == "__main__":
    src = sys.argv[1]; procs = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    items = json.load(open(src))["certified"]; t0 = time.time(); bad = []
    with Pool(procs) as P:
        for k, (ok, b) in enumerate(P.imap_unordered(work, items, chunksize=64)):
            if not (ok is True or (isinstance(ok, tuple) and ok and ok[0] is True)): bad.append((b, str(ok)))
            if k % 50000 == 0: print(k, len(items), "%.0fs" % (time.time() - t0), "not proved so far", len(bad), flush=True)
    print("DONE", src, "boxes", len(items), "proved", len(items) - len(bad), "not proved", len(bad), "time %.0fs" % (time.time() - t0), flush=True)
    json.dump(bad[:1000], open("reverify_full_notproved.json", "w"))
