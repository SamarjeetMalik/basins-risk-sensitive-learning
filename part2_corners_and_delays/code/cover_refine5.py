"""Pass 5: re-attempt the failed leaves of a previous pass with cover_mid3 (sharper corner condition Kc**), refining by up
to EXTRA levels.  Usage: python cover_refine5.py <src.json> <tag> <extra> [limit]"""
import sys, json, time
from multiprocessing import Pool
import cover_mid3 as CM2
EXTRA = int(sys.argv[3]) if len(sys.argv) > 3 else 1
def work(item):
    box = item[0] if isinstance(item, (list, tuple)) else item
    st = dict(ok=0, fail=0, skipped=0, failboxes=[]); out = []
    CM2.cover3(box, 0, EXTRA, st, out)
    return st["ok"], st["fail"], st["failboxes"], out
if __name__ == "__main__":
    src, tag = sys.argv[1], sys.argv[2]
    items = json.load(open(src))["failed"]
    if len(sys.argv) > 4:
        import random; random.seed(4); items = random.sample(items, int(sys.argv[4]))
    t0 = time.time(); res = []
    with Pool(10) as P:
        for k, r in enumerate(P.imap_unordered(work, items, chunksize=4)):
            res.append(r)
            if k % 2000 == 0: print(k, len(items), "%.0fs" % (time.time() - t0), "ok", sum(x[0] for x in res), "fail", sum(x[1] for x in res), flush=True)
    print("DONE refined", len(items), "ok", sum(r[0] for r in res), "fail", sum(r[1] for r in res), "time %.0fs" % (time.time() - t0), flush=True)
    json.dump(dict(certified=[c for r in res for c in r[3]], failed=[f for r in res for f in r[2]]), open("../logs/cover_refine_%s.json" % tag, "w"))
