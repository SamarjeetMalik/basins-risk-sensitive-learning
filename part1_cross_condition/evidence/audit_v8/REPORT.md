# Audit v8: "Every gamma up to 1"

Text audited: `audit_v8/as_audited.tex` (lines 5419-5630, plus every line changed from `proofs_lottery_sharing.pre_gap.tex`).
Code audited: `gap_to_one/` and `gap_to_one/as_run/`. I changed nothing outside `audit_v8/`.

## Summary

**I could not break the result.** There are no fatal and no major findings. I also proved the near region again with my own
formulas, coordinates and interval arithmetic, down to kappa = 0, without using Lemma Wlow, Lemma nearK or the hypothesis f > 0.
That proof gives a **larger margin: W > kappa/2**. With Lemma farone, the constant in Theorem allone can therefore be 1/2 instead of 1/4.
The smallest value I found by optimisation agrees with the paper's 0.5835 kappa. The minor findings M1-M13 concern text, documentation and one unlabelled log.
One of them (M1) is an undocumented substitution in the verifier that is safe, but only for a reason the text does not give.

| Result | Verdict |
|---|---|
| eq:unitsone | **sound** (derived by hand; exact polynomial identities; compared with J at 150 digits) |
| f > 0 and g <= 0 at every saddle used, degenerate ones included | **sound** |
| eq:Wzero, W0 >= 0 | **sound** |
| Lemma Wlow | **sound**; the hypotheses are sufficient (M1, V > 0 are not needed in the proof) |
| eq:pcoord | **sound** (wording: M8) |
| Lemma nearK, as used here | **sound**; its conclusion also has my own interval proof (I did not recheck its hand proof line by line) |
| Lemma farone | **sound**; min{x,y} <= s is not needed |
| Proposition nearone and its computation | **sound**, with the usual software and hardware assumptions; M1 and M2 are documentation caveats; independently proved, with margin 1/2 |
| Both saved certificates | **valid**: identical rerun, my own tiling check, and all 1,231,119 boxes proved with my formulas |
| Theorem allone | **sound**; the stronger X/(S gamma) > kappa/2 also holds |
| Corollary allgamma | **sound for gamma > gamma-bar**; for gamma <= gamma-bar it rests on Corollary allparams, whose runs I did not audit |
| Table tab:ranges and the changed passages | **correct**; two older passages need updating (M5, M6) and one is dated (M7) |

## Findings

### Fatal: none
### Major: none

### Minor

**M1. The 1e-290 substitutions are undocumented, and they are safe only for a reason the text omits.** `verify_gap.tests`: `tiny` in `b_om`, `b_ku` and `lnr`.
When inf omega = inf u = 0, the code replaces a zero lower bound on B by 1e-290. This gives a finite "upper bound" on B^-kappa that is false
for some points of such a box. In the same way, when inf p = inf u = 0 the lower bound on ln(B/Zbar) becomes finite (about -667), which is false for some points.
This is safe because every point of Proposition nearone has omega > 1/4 or u > 1/4. Then B >= kappa/16, and the numerator p s^2+(1-p)u^2 is at least 0.06,
so both values stay valid at the points that matter. (kappa/16 is far above 1e-290 at the depths reached.) If only one of inf omega and inf u
is zero, the valid bound is the smaller one, so it is used. In the certificates, neither case occurs: `clamp.out` finds 0 boxes labelled 2 or 4 with inf omega = inf u = 0 and 0 boxes
labelled 4 with inf p = inf u = 0.
*Fix:* give this argument in the text and in the code. Better, return an infinite bound in these cases in any future version. No rerun is needed.

**M2. The description of the computation leaves out steps that a reader needs to check it.** In the three-test list (after Prop. nearone), it does not say that:
(a) T3 can be negative, so a lower bound on B^-kappa is also needed. The code uses max(sup B,1)^(-sup kappa);
(b) when a box straddles epsilon = u, q_max is enclosed by [inf u*eps, sup (u+eps)^2/4]. This is exactly where the earlier v error was;
(c) the lower bound on ell comes from the lower endpoint of Y and the upper bound from the upper endpoint. "since ell increases in Y" does not make this clear;
(d) the lower bound on g uses f > 0 to replace -eta(1-2kappa)f by -eta max(sup f, 0).
*Fix:* add one clause for each.

**M3. The range of the `check_formulas.py` sample is not stated.** The text says that Lemma Wlow's bound held at all 19,488 points. The script only samples kappa <= 0.0151 and omega+alpha+beta <= 2. The proposition
covers kappa <= 0.0509 and omega+alpha+beta < 4. (`fuzz.py` does cover the full range.) Also, its error for G and X is |difference|/(1+|value|), not
a relative error, so "largest relative error" is not quite right. *Fix:* state the range and say "scaled error", or rerun on the full range. My check covers the full range and compares with J itself:
13,821 points, no violation (`mine/check_identities.out`).

**M4. The opening sentence claims too much.** Lines 5421-5422: "proves (C_x) for every gamma >= gamma-bar in one argument, with an explicit margin".
The margin is proved only for rho < tau eta^2. For rho >= tau eta^2, Lemma coop gives X > 0 with no margin, so there are two arguments. C > 0 and the need for a diagonal saddle are also missing.
*Fix:* "For C > 0 and a diagonal saddle, it proves (C_x) for every gamma >= gamma-bar. For rho < tau eta^2 (Lemma coop covers the rest), it gives an explicit margin."

**M5. An older passage contradicts the new result.** Line 6155 (open problems): "so a computer-assisted proof would need an asymptotic analysis there". This
subsection is such a proof. It uses an exact subtraction and no asymptotic expansion. Lines 2362-2373 ("a computer-assisted proof would ... combine ... an asymptotic expansion in the corner") are
corrected later, at 2376, but line 2376 says Theorem allone "settles the second item". It replaces that item; it does not supply the expansion.
*Fix:* at 6155, say "a box-by-box computation in the original coordinates cannot reach the corner; Theorem allone handles it by subtracting W0 exactly".
At 2376, replace "settles" with "makes unnecessary".

**M6. An older number is too narrow.** Line 2342: "With 1-gamma = c sqrt(rho) the value is about 0.65--0.74 sqrt(rho)", with no range for c. The value depends on c.
At tau=1/2 and eta=1, at the fold, the limit is sqrt(U) h(U), where U = c^2 and h is the paper's limit expression. It is 0.6534 at c=1, but its minimum is **0.4014 sqrt(rho) at c = 0.6142**. Computed from J
at kappa = 1e-4 and 1e-8, it is 0.40208 and 0.40139 (`mine/limit.out`). The paper's new minimum (0.5835 kappa, at c = 0.771) is itself 0.450 sqrt(rho), below 0.65.
This older error affects no proof. *Fix:* give the values of c behind "0.65--0.74" and add the minimum, 0.401 sqrt(rho).

**M7. A dated sentence.** Lines 5666-5667: "In the corner, every rho is now covered, using Corollary rhobig for rho >= rho_1". This is true, but Theorem allone and Lemma coop now cover every
rho, and the bullet just after says the non-explicit constants are no longer needed. *Fix:* cite Theorem allone and Lemma coop.

**M8. "Why T_3 does not blow up" is imprecise.** (a) "T_3 is bounded" should be "T_3 is bounded below". As p -> 0 and q -> 0, ln(B/Zbar) -> +infinity, which helps. (b) The logarithms cancel inside T_3, but T_3
is multiplied by B^-kappa, which also contains ln(1/kappa), and B^-kappa also appears in f_a. It stays bounded because it contains only kappa ln B, and
kappa ln(1/kappa) -> 0. The paragraph should say so. In the same way, "no factor ln kappa left" in "The idea" is true only if B^-kappa is not counted. (c) W0 is never exactly zero in the
proposition's domain, because omega > 0 there. *Fix:* say that W0 tends to zero only as tau -> 1/2, omega -> 0 and alpha+beta-u -> 0 (for bounded omega, u, alpha and beta).

**M9. The list of shared ingredients is incomplete.** Line 5618 says that Corollary allhigh's second proof "shares Lemmas coop and nearK and the interval arithmetic code". It also shares
Remark cCplus and the bounds of Theorem crossbound and Proposition crossref (used in farone, tauhigh and caphigh's test (b)), and the identities for X and R_tau.
*Fix:* list them all.

**M10. A citation that looks circular.** The subsection says it does not use Theorem tauhigh, but farone's proof says "As in the proof of Theorem tauhigh" for the Q bounds. They come from Theorem crossbound and
Proposition crossref, so nothing is circular. *Fix:* cite those two directly.

**M11. The unsound pilot output also appears without a label.** `gap_to_one/pilots/pilot1.log` is byte-identical to `pilot1_UNSOUND_v0.log`, and v0 reproduces its counts (189,031 evaluations;
v1 gives 188,621, as in `pilot2.log`). So one unsound log is unlabelled. I reran `km0.02.log` and `spoil0.3.log`: both match v1 and not v0. I did not rerun the other km and spoil logs.
The text says the first version "also reported that every box was certified". That run covered only kappa <= 0.0151 and omega+alpha+beta < 2, not the final box. *Fix:* label or remove the duplicate, and state that range.

**M12. Two larger margins were tried, but the text does not say so.** `pilots/z4_m0.4.log` and `z4_m0.5.log` (thresholds 0.4 and 0.5) ran out of budget, with 1,480,965 and 1,788,096 boxes open. The choice of 1/4 comes from
the verifier's cost, not from the problem. *Fix:* say so, or use 1/2 and cite my proof (below).

**M13. Box counts look like more evidence than they are.** Because p, kappa and omega are bisected separately, many boxes contain no point with p = omega/(omega+kappa). In a random sample of 60,000 boxes from the 1/4
certificate, 26,965 (45%) contain no such point, decided in exact arithmetic. This includes 18,803 of the 48,691 sampled boxes labelled W (39%). The verifier's empty-box test misses them because omega appears twice in p(omega+kappa)-omega.
In my tighter form, omega(1-p)-kappa p, each variable appears once on each side of the subtraction. This does not affect soundness. It also helps explain why `fuzz_cert.py` skipped most points. *Fix:* optional; one sentence would help.

**Simplifications (not errors).** The hypothesis f > 0 in Proposition nearone is not needed: my proof never uses it. The condition min{x,y} <= s in Lemma farone and the conditions M1, V > 0 in Lemma Wlow are not needed either.

## What I checked

### 1. eq:unitsone, the saddle conditions and lem:nearK
- I derived each term by hand from the definition of J. With my own polynomial class over the rationals, I verified 26 identities exactly. They cover A, B, Q_d, m1, m2, m3, Q1-Q3,
  the u-derivatives (through s as well) of A, B, Q, M1, V and u-eta omega s, rho-eta^2 = -eta^2(1-kappa omega), and every polynomial in Lemma Wlow. All hold (`mine/check_identities.out`).
- **Comparison with J.** X comes from a truncated Taylor algebra applied to J, R_tau from dJ/dx at (s,s), and R_tau' from a 150-digit finite difference. I compared one point in ten of 13,821. The largest error
  is 2.6e-71 for F and X and 1.8e-60 for G. F is compared by relative error, X and G by |difference|/(1+|value|).
- **Saddles.** D = gamma rho^gamma s^(2 gamma-1)(C-R_tau). If D goes from - to + at a zero, R_tau' <= 0 there, and this includes degenerate zeros. With C = R_tau(s) > 0 and the positive factors in eq:unitsone, this gives f > 0 and
  g <= 0. The final step needs xi > 0, which holds because xi > kappa/4.
- **lem:nearK.** The theorem applies it with rho <= kappa eta^2/4 (equivalent to omega <= 1/4) and kappa <= 0.051, as its hypotheses require. It gives the strict inequality u > 1/4. **I also proved its conclusion with my own intervals** (`mine/nearK.cpp`).
  For 0 < kappa <= double(0.051), all tau in [0,1/2] and eta in (0,1], omega in (0,1/4] and u in [0,1/4], I get g > 0. It takes 8 boxes. It uses A^2/B <= 9.2/kappa, proved in the file's header. double(0.051) is 3.3e-18 below 0.051, so this covers
  every kappa <= 0.0509 but not quite the lemma's full range. I did not check the lemma's hand proof line by line again.

### 2. Lemma Wlow
I derived all four groups again. Group 2 is exact for either sign of c1. Group 3 is exact after dropping a non-negative term and using c2 >= 0 and Z2 <= Z1. Group 4 uses xy <= s, Z3 <= Zbar,
and the fact that h decreases. Its bracket is non-negative, so (B/Zbar)^kappa >= 1+kappa ln(B/Zbar) is used in the right direction. B^-kappa factors out exactly, so the sign of T3 does not matter. Group 1 needs kappa <= 1/2, f > 0 and T4 > 0.
Numerical checks: no violation of any of the four group claims or of the final bound at the 13,821 points (80 digits). I also **minimised the slack by differential evolution**
for kappa = 0.5, 0.3, 0.0509, 1e-3 and 1e-6, with s, x and y allowed close to 0. Every optimum was a rounding artefact in double precision. At 90 digits, the slack at each is positive
(5e-12 to 2.6e-8; `mine/wlow_opt.out`).

### 3. Lemma farone
I checked every step by hand, including the bounds it takes from crossbound, crossref and cCplus (c_C and e_B included), the inequality Q1 >= eta/2 when xy < 1/4, and the statement that rho e_B increases. The order of moves
is valid. With rho and zeta fixed at the original point, the bound decreases in tau, and then at tau = 1/2 it decreases in eta. The constraint zeta <= 0.051/rho comes from the original eta and does not change during the moves.
The endpoint values are 0.08265 and 0.07925, so "0.0826" and "0.0792" are right. The rounding of 0.324 and 0.019 goes the safe way. All points of (0,1]^2 and any s with R_tau(s) > 0 are covered.
Numerical checks: differential evolution without the min{x,y} <= s condition gives a smallest X/(S gamma) of 0.4343, 0.4342, 0.4049, 0.3776 and 0.3750 at kappa = 0.051, 0.0509, 0.02, 1e-3 and 1e-6. Each optimum has tau=1/2, eta=1
and omega=4. This approaches 3/8, the leading-order value (1-tau eta-tau/z at z=4). The hand bound (eta >= 1/2) is never below 0.0801 at 6e7 random points (`mine/search3_far.out`).

### 4. Proposition nearone and the code (read line by line)
- **Coverage.** q_max is right. v is now a single global function of the point, and q_max = 0 is handled. The lemma's bound depends on alpha and beta only through Sigma and q, so both orders of x and y are covered. The removed sets
  (omega <= 1/4 and u <= 1/4; z >= 4) match the strict hypotheses. Adding the boundary values kappa, eta and omega = 0 is harmless.
- **Edges.** double(0.051) = 0.051 - 3.3e-18, which is above 0.0509. 0.25 and 4 are exact. 1-gamma-bar = 0.05+4.4e-17, which is below 0.0509.
- **Redundant variables.** Treating p, kappa and omega separately only enlarges the set checked. I found no place where this is not valid.
- **Bounds.** I checked both B^-kappa bounds, the ell enclosure (including when ln Y changes sign), omega/Zbar, ln(B/Zbar), the sign of `coef`, the dropped kappa um^2/B term (a lower bound), the lower bound on W0/kappa, the sup f step in the
  g test, and f_a. Some intermediate intervals have invalid upper endpoints, but only their lower endpoints are used, and only with non-negative multipliers. The substitutions are covered in M1.
- **Interval code.** NaN is not certified (np.min, np.maximum and comparisons handle it safely). Division by an interval that reaches zero gives the whole line. The log patch fixes the known defect. I evaluated all 1,231,119 saved boxes again and counted the inputs to the logarithm:
  **0 NaN, 0 infinite and no label changes**. 18 of these inputs were intervals with no positive part; the verifier treats them as having no lower bound. Their exp and log gave 0 violations at 80,000 points.
- **Fuzzing their bounds.** I compared `verify_gap.evaluate` with my own cancellation-free values, which match J to 5e-16 on 300 points. On 7,879,316 random boxes around valid points, including edge cases, there were 15.6 million comparisons each for g and W.
  There were **0 violations, and no valid box was labelled as needing no check** (`mine/fuzz_theirs.out`). Comparisons allow a small floating-point tolerance: for W, 1e-9 + 1e-14/kappa; for g, 1e-12(1+|g|).
- **Bisection.** Cuts are at shared floating-point midpoints. A box that is not certified is either split or listed as open. My tiling check confirms that nothing was lost.

### 5. My own proof (`mine/`; rebuild with `mine/REBUILD.sh`)
**What it proves.** For every 0 < kappa <= double(0.051), all tau in [0,1/2], eta in (0,1], omega > 0 and u > 0 with omega > 1/4 or u > 1/4, and all alpha, beta >= 0 with max{alpha,beta} >= u
and omega+alpha+beta < 4, either **g > 0 or W > kappa/2**. This covers the whole near region, down to kappa = 0, including the degenerate corner and all regimes of omega/kappa. I also proved it for the thresholds 0 and 1/4.
Together with my proof of nearK's conclusion, it covers the region near (1,1) without Lemma nearK or Lemma Wlow. The far region still uses Lemma farone.
So for kappa <= 0.0509, at the saddles of Theorem allone, X/(S gamma) > kappa/2. In the far region, 0.07 > kappa/2.

**How it differs.**
- **Formulas.** It uses none of the paper's polynomials or T1-T4. Each quantity is stored as "c + kappa r", with enclosures of c, r and the value. Products, inverses and powers are propagated automatically from the formulas I derived, so r encloses the
  first-order part exactly, and no expansion by hand is needed. The sum of the c parts is W0. It keeps Z2 exactly, keeps xy instead of s in Z3, keeps 2 kappa^2 um^2 B^(-1-kappa) in g, uses a sharper
  enclosure for ell, and uses the exact minimum over tau of the affine bound (at the two ends).
- **Coordinates.** There is no redundant p and no v. Chart 1 has omega = kappa t with t in [0,4], normalised by kappa. Chart 2 has kappa = omega sigma with sigma in [0,1/4], normalised by omega. kappa^-kappa and omega^-(omega sigma) are enclosed using -x ln x, which is finite at 0.
  The other coordinates are tau, eta, u, max-u and min. Each order of x and y has its own run.
- **Arithmetic.** It is C++ with my own 1-ulp outward rounding, and my own exp and log series with remainder bounds (compiled with -ffp-contract=off). It shares no code with `verify_p1.py` or mpmath.

| threshold | chart 1 (two orders) | chart 2 (two orders) | result |
|---|---|---|---|
| 0 | 49,196 and 49,146 boxes | 56,039 and 55,988 boxes | all four PROVED |
| 1/4 | 130,656 and 130,770 boxes | 106,767 and 106,811 boxes | all four PROVED |
| 1/2 | 1,390,797 and 1,389,596 boxes (max depth 78) | 267,465 and 267,472 boxes (max depth 57) | all four PROVED, no box open |

**Checks of my code (numerical).**
- Interval +, -, *, / and squares against exact rationals: 1,027,548 checks, no violation.
- exp and log: 160,000 comparisons with mpmath, no violation. ell: 120,000, no violation.
- Box bounds against **J itself** (at 110 digits): 80,000 boxes, no violation. Against my fast formulas, with a small tolerance (W: 1e-8 + 1e-15/kappa; g: 1e-12(1+|g|)): another 1,438,200 boxes, no violation.
- Controls:
  - Chart 1 with the W test turned off left 119,203 boxes unproved at the depth limit (160 cuts). With the g test turned off, it was not proved after 3 million evaluations. Both runs stopped at that budget. They show that the proof was not found within these limits, not that it is impossible.
  - Chart 2 at threshold 0 is proved even without the g test.
  - At threshold 0.6, above the found minimum of 0.5979 at kappa = 0.0509, chart 1 was not proved after 30 million evaluations. Again, the run stopped because of its budget.

**Their saved boxes, all proved again with my formulas (`mine/certre.cpp`).** Not a sample: **all 141,269 boxes of cert_m0 and all 1,089,850 boxes of cert_m025**, each for its saved label and threshold (up to 16 extra cuts allowed). **There were no failures.** 131,372 and
1,069,313 were proved without cutting. This includes the empty labels.
- Of 125,868 points in a random sample of 60,000 saved boxes, none violated my bounds (numerical). In the same sample, exact rational arithmetic found no box that I had wrongly called empty (`mine/audit_certre.out`).
- With at most 4 cuts, the controls behaved as expected. In a sample of 2,180 boxes from cert_m025, trying to prove every box with one fixed label failed on 1,102 with W/kappa > 1, on 549 with g > 0, and on 1,183 with "empty". In a sample of 2,019 boxes from
  cert_m0, the saved labels at threshold 1/4 failed on 191 boxes (`mine/certre_controls.out`). Many boxes pass these tests honestly, because they are empty or g > 0 really holds on them.

### 6. Certificates and reruns
- **Rerun.** I ran `as_run/gap_to_one/verify_gap.py` again for both. **lo, hi and code are bit-for-bit identical, and even the npz files have the same SHA-256.**
- **`check_cert.py`** accepted both: 0 failures, and the tiling is exact (`rerun/check_m0.out`, `rerun/check_m025.out`).
- **My tiling checker** (`my_tiling.py`) does not rebuild the bisection tree. The boxes' volumes, added as exact rationals, equal the root volume. A recursive spatial search with an all-pairs test at the end found no overlapping
  interiors. All boxes are finite, inside the root box and have positive widths. Together these show that the boxes fill the root box exactly, for both certificates. Two controls (one box removed, and one box enlarged by 1 ulp) were both detected.
- **Fingerprints.** `SHA256SUMS` and `runs/SHA256_leaves` both match (run the checks from `as_run/`). The `as_run` copies of verify_gap.py, check_cert.py and verify_p1.py are identical to the current files.
- **Their checks.** I reran `check_formulas`, `fuzz`, `fuzz_cert`, `controls`, `check_far` and `margin_gap`: all outputs are **byte-identical** to the saved ones. I checked the reported results quoted in the text: box, evaluation, depth and test counts, and the reported minima.
  They match, apart from the issues in M3. The timings also agree with the saved logs.

### 7. Counterexample search (numerical, not a proof)
Differential evolution placed u at a root of g plus an extra distance. It used logarithmic scales from 1e-14 to 1 for 1/2-tau, 1-eta, the extra distance, max-u and min, and omega from 1e-8 kappa to 4. This reaches alpha*beta > 0 and both alpha and beta close to u.
I computed the minima without cancellation and recomputed each one from J at 100 digits. It found no counterexample. The smallest values of xi/kappa and X/(S gamma kappa) are:

| kappa | 0.0509 | 0.03 | 0.01 | 1e-3 | 1e-4 | 1e-6 | 1e-8 to 1e-10 |
|---|---|---|---|---|---|---|---|
| min xi/kappa = min W/kappa on g <= 0 | 0.597858 | 0.597556 | 0.591511 | 0.584919 | 0.583701 | 0.583502 | 0.5835 |
| min X/(S gamma kappa) | 0.695707 | 0.663842 | 0.619388 | 0.588973 | 0.584238 | 0.583510 | 0.5835 |

- For kappa >= 1e-8, every minimum is at tau=1/2, eta=1, g=0 and the edge point (0,u) or (u,0). At 1e-10 and 1e-12, some have 1-eta about 2e-14, which is the same point to numerical accuracy. omega/kappa goes from 1.611 (at kappa = 0.0509) to 1.6813.
- **At kappa = 1e-12**, the fast formula gives 0.583498 for all three quantities. The values recomputed from J at 100 digits are 0.58343 to 0.58354. They differ because g <= 0 holds only to about 1e-16, and g/kappa enlarges that error. Dividing by kappa amplifies it, so read these as agreement
  to about four digits.
- **The limit.** The paper's expression has its minimum at U = 0.594767 (omega/kappa = 1.68133), where it is 0.583498461. The search found nothing smaller, apart from the rounding differences at 1e-12. It suggests the true infimum is about 0.5835, but only a numerical search supports this. What is proved is 1/2.
- **Direct search.** I also minimised X/(S gamma kappa) in the original variables over the whole set of Theorem allone, including points far from (1,1). The smallest values are 0.695707, 0.643910, 0.604261, 0.588973, 0.583592 and 0.583500 at kappa = 0.0509, 0.02, 5e-3, 1e-3, 1e-5 and 1e-7
  (`mine/search3_direct.out`). They agree with the near-region search wherever both use the same kappa.
- A first search with SLSQP from random starts (`mine/search.out`) was unreliable for kappa <= 1e-4. It got stuck at higher values and stopped with an error before reaching 1e-9. `search2.py` replaces it, and I did not use those results.

### 8. Changed passages and the table
I read every changed passage in the diff and searched the paper for kappa_0, gamma-hat, "open", "not explicit" and gamma -> 1. **Nothing I found still says that gamma-hat < gamma <= 1-kappa_0 is open after this subsection.** Line 5317 says it is open "after the results of this
subsection" (the earlier one), and then says that Theorem allone covers it. That is correct. Table tab:ranges is correct, including gamma >= 0.9491 (kappa <= 0.0509) and its limit to rho < tau eta^2. Lines 2302, 4572, 4602, 4689, 5183, 5671, 6072 and 6174-6181 are correct.
(Line 4572's new sentence relies on the previous sentence's "for configurations with C>0".) M5, M6 and M7 list what is out of date.

## Proved, or only numerical
- **Proved by me, by hand or in exact arithmetic:** the identities; Lemmas Wlow and farone and the steps of Theorem allone (checked line by line). The tiling of both certificates (exact arithmetic, done by my program).
- **Proved by me, by computer:** the near region with threshold 1/2, nearK's conclusion, and all saved boxes with my formulas. These proofs assume that my C++ code, the compiler and IEEE-754 arithmetic are correct.
- **Only numerical:** the fuzz tests; the comparisons with J; every search, including the minimum 0.5835; the controls; and the claim in M6 that 0.401 is the minimum over c.

## What I did NOT check
- The computations behind Corollary allparams, and Theorems cap, caplow, caphigh and endshigh. I did not recheck the hand proof of Theorem tauhigh. Only the bounds it shares with farone were checked.
- The hand proof of Lemma nearK line by line. I checked how it is used, and proved its conclusion in a different way.
- That (C_x) implies the results about basins (Theorem pairexists and later). Also the model section. I used the paper's formulas for Q1-Q3 and that q_- is proportional to xy.
- A formal (machine-checked) proof, or a different computer. Their reruns and my proof used the same Mac. My C++ and their numpy are different software but use the same processor. I did not run the C++ intervals again in a multiple-precision library; I only compared them with high-precision values.
- The other pilot logs (M11). Rerunning a program shows that its output is reproducible. It does not show when the saved runs were made.
- Whether any constant above 1/2 can be proved.
- The older line "0.65--0.74 sqrt(rho)" (M6) beyond recomputing the function it describes. I did not look at that audit's data.
- I did not build the PDF or check its layout or references.
- This is an AI audit, not a human review.

## Files
`mine/iv.h, core.h, prove.cpp, nearK.cpp, certre.cpp` (proofs; hashes in `mine/SHA256_mine`). `mine/proof_m*.out`, `nearK.out` and `certre_m*.out` are their outputs. `mine/check_identities.*`, `test_core.*` (the saved output is seed 2 with 60,000 boxes; the other 20,000 boxes
were seed 1, whose output I did not save), `fuzz_mine.*`, `fuzz_theirs.*`, `audit_certre.*`, `ops_test.*`, `wlow_opt.*`, `search2.*`, `search3*`, `limit.*`, `ctl_*.out` and `certre_controls.out` are the checks and searches. `my_tiling.*`, `clamp.*` and `rerun/` cover the certificates.
`certre` reads binary copies of the certificates, which `tobin.py` writes to a directory you give it (I used the scratchpad).
