import json, sys, random
import reverify_t5 as R
items = json.load(open(sys.argv[1]))["certified"]
bad = [ (b,c,w) for b,c in items for ok,w in [R.check(b,c)] if not ok]
print("ALL", len(items), "failed", len(bad))
random.seed(5); pick = random.sample(items, 40)
for name, mod in (("alpha*1e3", lambda c: dict(c, alpha=c["alpha"]*1e3)), ("sigma*1e-3", lambda c: dict(c, sigma=c["sigma"]*1e-3)),
                  ("p=1", lambda c: dict(c, p=1.0)), ("M=1 (coarse chain)", lambda c: dict(c, M=1))):
    nf = 0; reasons = {}
    for b, c in pick:
        try: ok, w = R.check(b, mod(c))
        except AssertionError: ok, w = False, "assert"
        if not ok: nf += 1; reasons[w[:2]] = reasons.get(w[:2], 0) + 1
    print("control", name, "failed", nf, "of", len(pick), reasons)
