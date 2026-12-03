# builds verify_hi.py (target X^ > kappa/4, gamma in [1/2, 0.95]) from the frozen mid_gamma verifier; every replacement must match once
s = open('../mid_gamma/as_run/mid_gamma/verify_mid.py').read()
def r(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a); s = s.replace(a, b)
r('"""Verifier for gamma in [1/2, 0.95] and every tau, eta, rho < tau eta^2 (replaces the older runs for this range, which used the log with the NaN defect).',
  '"""MARGIN verifier for gamma in [1/2, 0.95] and every tau, eta, rho < tau eta^2: proves X/(S gamma) > kappa/4.  Adapted from mid_gamma/as_run.\neta^(-2k) >= 1, so X^ > kappa/4 is enough.  NS excludes a saddle and needs no margin.  Below, "X > 0" in B and C now means X^ > kappa/4.')
r("(max(al, be) >= k tau/(gamma (1-eta)), at most 0.5556 < UF, is the far lemma.)",
  "(max(al, be) >= UF = 1: X/(S gamma) > gamma (1-eta) - k tau/max(al,be) >= 0.9 gamma - k/2 - 1e-15 = 0.9 - 1.4 k - 1e-15 > k/4, far lemma.)")
r("4 X^ > 0, 6 X^ > 0 by the cooperative bound\n  X^ > Z1^(-1-k) [gamma (1+rho-eta) Z1 - k (tau - om)]   (lem:farlow).",
  "4 X^ > k/4, 6 X/(S gamma) > k/4 by the cooperative bound\n  X/(S gamma) > Q1^(-k) [gamma (1+rho-eta) - k (tau - om)/Z1], Q1 <= 1   (lem:farlow).")
r("E0, UF, GL, GH, BMAX = 0.1, 0.6, 0.5, 0.95, 0.45", "E0, UF, GL, GH, BMAX = 0.1, 1.0, 0.5, 0.95, 0.45")
r("        coop = (g*c2)*Z1 - k*pos(tau - om)                   # > 0 everywhere on the box => X > 0 (needs only C > 0)\n        return nnl(dn(mix(tau, nnl(dn(f1 + f3)), f2) + ct)), nnl(coop.lo)",
  "        km = up(up(1 - g.lo)*0.25)                           # >= kappa/4 on the box\n        coop = (g*c2 - P(km))*Z1 - k*pos(tau - om)           # > 0 everywhere on the box => X/(S gamma) > kappa/4\n        return nnl(dn(dn(mix(tau, nnl(dn(f1 + f3)), f2) + ct) - km)), nnl(coop.lo)")
s = s.replace('MID run', 'HI run').replace('MID VERDICT', 'HI VERDICT').replace('verify_mid.py CASE', 'verify_hi.py CASE')
open('verify_hi.py', 'w').write(s)
