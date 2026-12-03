import json, sys, random
sys.path.insert(0, "../../code")
import reverify_t5 as R
import cover_verify_mpfr as V, cover_verify_mpfr_full as VF
items = json.load(open("../../logs/cover_refine_t5.json"))["certified"]
random.seed(5); pick = random.sample(items, 60)
# K-specific control: sigma*0.5 with alpha kept (raises B via (sigma/ell)^(g-1) while side conditions mostly hold)
orig = R.pw
reasons = {}
for b, c in pick:
    ok, w = V.check(b, c, N=c["N"], M=c["M"]); reasons[w[:2]] = reasons.get(w[:2], 0) + 1
print("old (Kc*) verifier on 60 t5 boxes:", reasons)
r2 = {}; r3 = {}
for b, c in pick:
    ok, w = VF.check(b, c, N=c["N"], M=c["M"]); r3[w] = r3.get(w, 0) + 1
print("project full verifier on same 60:", r3)
# K control: base*1.3 by scaling gamma rho^g factor: emulate by inflating rho-independent constant via sigma*(1.3)^(1/(g-1)) is box-dependent; instead patch R.check's base via ell
for fac in (0.9, 0.7):
    nf = {}
    for b, c in pick:
        ok, w = R.check(b, dict(c, sigma=c["sigma"]*fac, alpha=c["alpha"]*fac))
        nf[w[:2]] = nf.get(w[:2], 0) + 1
    print("control sigma,alpha *", fac, nf)
