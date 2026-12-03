# Audit v11: "An explicit margin for every gamma"

Audited text: `as_audited.tex`, SHA-256 fe57397d120dd07db7c624a53b218c0a551f178b4f5a856fbe12289ead2ae23a.
1 December 2026. By an AI session. Not a human review. The PDF was not compared with the source.

## Verdict

**No fatal or major error found.** Lemma 99, the reductions, Propositions 100 and 101 and Theorem 102 hold up to every check below (what they rest on is in section 7).
I proved what Theorem 102 needs from computation for gamma <= gamma-bar in separate C++ code, and re-proved all 49,416,276 saved labels (no failures).
The case gamma > gamma-bar rests on Theorem thm:allone, which I did not audit again.
There are 13 minor points. m1 and m2 are false statements in the explanatory text. Neither is used in a proof.

## 1. Findings

Fatal: none. Major: none.

### Minor: false or wrongly located statements
- **m1. "How much room", gamma >= 0.12 (line ~6465; same source at ~6348).** "It is the limit as C -> 0+ ..., near gamma = 0.12, eta = 0.109" is wrong in place and value.
  As C -> 0+ and then (x,y) -> (0,0), the limit is kappa(rho - tau eta^2) + gamma(1 + rho - eta). Solving F_R = G_R = 0 at tau = 1/2 and eta = 1 (60 digits) gives **0.0428582** at gamma = 0.12, rho = 0.482858, s = 0.917882
  (0.0312779 at gamma = 0.1 and 0.0196488 at 0.08). The last two agree with the 0.0313 and 0.0197 already in the paper. It grows as eta falls: 0.04898 at eta = 0.99, 0.06085 at eta = 0.97. My scan of 6 values of eta found points with F_R -> 0+ only at eta = 1. (This is a search, not a proof that eta = 1, tau = 1/2 is the minimiser.)
  In `explore_margin.py`, 0.109 is a *separate* output: the smallest eta of ANY saddle-type point. Its 0.0419 uses every sampled point with 0 < F_R < 2e-3 in the limit formula, so it is not the limit. My searches with the C term reached 0.0454.
  Fix: "about 0.0429; the limit ..., at tau = 1/2, eta = 1, rho ~ 0.4829". At ~6348, change 0.042 to 0.043 and "Near that limit at gamma = 0.12" to "At gamma = 0.12", so that eta = 0.109 is not tied to the limit. Evidence: `attack/limit.out`, `limit2.out`.
- **m2. Why the old units are not enough (line ~6353).** "At points of K_x with fixed x,y<1 ... As gamma -> 0 and rho -> 0, X/(S gamma) -> 0" is false, for two reasons.
  (i) In this range every saddle is within 1.31 sqrt(rho) of 1, so s_1 -> 1 and points with fixed x,y < 1 leave K_x. (ii) With the C term, the limit 0 needs gamma^2/rho -> 0. At gamma = 1e-4, rho = 1e-16, tau = 1/2, eta = sqrt(rho), (0.5,0.5), X/(S gamma) is 20,512 (0.0004 without the C term).
  Fix: "At points of the fixed square [0.43,s]^2 with fixed x,y<1, X/(S gamma) -> 0 if gamma -> 0, rho -> 0 and gamma^2/rho -> 0." Evidence: `attack/remark.out`. The need for a square proportional to l stands.
- **m3. "R may never be needed" (line ~6466).** The cited search (`audit_v9_low/checks/multi.py`) only used omega <= tau. R is for rho >= tau eta^2 (omega >= tau). Fix: say that search did not cover this range, or cite a new one.
  My 25,000 parameter draws gave 12,267 configurations. 91 had several saddles, all with gamma >= 1/2. This sample is coarse.
- **m4. "Between a half and a third" (line ~6464).** At gamma = 0.5 the ratio is 0.125/0.2464 = 0.507 > 1/2. Fix: "between about 0.34 and 0.51 times".

### Minor: statements broader or narrower than the evidence
- **m5. Theorem 102, "in two cases".** This omits sets that the proof also covers when rho >= tau eta^2: all of (0,1]^2 if gamma < 3/32 and rho - tau eta^2 >= 1/29 (Lemma 99(a)), and {min <= s_k} if 3/32 <= gamma < 1/2 (Lemma 99(c)). The caption of Table tab:ranges sends readers to the theorem for those sets.
  Fix: list both cases. Also say that for gamma >= 1/2 and rho >= tau eta^2 the result on all of (0,1]^2 does not need s_k to exist. The theorem now names "the largest saddle" for all gamma >= 1/2, but the proof does not show there is one in that subcase.
- **m6. "Lemma (b) and (c) ... held wherever their hypotheses did".** `check_margin_formulas.py` tests (b) only where min{x,y} <= s; (b) claims all of (0,1]^2. 27,480 is the number of draws, not of tests of each bound. Fix: say both. (I tested (b) on the whole square: section 5.)
- **m7. Pilot depths 136-150 (line ~6347).** This is right for C1 (139), B1 on [0.12,0.15] (136) and A3 on [0,0.01] (150). The other unfinished A3 pilot, on [0.08,0.12], reached only 72 (`pilots/lo_unscaled/`). Fix: say "the part of A3 with gamma <= 0.01".
- **m8. "each replacement must match exactly once" (line ~6343).** `make_hi.py` and `make_lo.py` each end with three unchecked renames (of log text only). Fix: "each change to the mathematics". Rerunning the scripts in memory gave the frozen programs byte for byte (`checks/build_check.out`).

### Minor: records and reporting
- **m9. An unfinished pilot is missing from "Mistakes along the way".** S1 first ran to z = 8 and stopped with 240,000 open boxes (hull z in [4.65,8], `superseded/co_pilots_try1/S1.txt`). The split was then moved from 8 to 2. The text mentions only Q1 and Q2. Fix: add it.
- **m10. "With it fixed, every sampled box was re-proved" (the 2,002 boxes).** No saved output shows this. The text says only that the *first* run's output is missing. The later full run had three failures in a larger sample, so a reader cannot check it. Fix: say the rerun is not saved either, or rerun it and save the output.
- **m11. Wording about the two P1 boxes.** The full run allowed 14 cuts. The 22-cut test was a separate diagnostic (`dbg_p1.out`), and the old checker is `superseded/cert_co_seed41.py`, which the text does not name. `dbg_p1b.out` says 2,288 of the 2,480 pieces can have q1 = 0. Only the later `dbg_p1c.out` says "enclosures reach 0" for all 2,480. Fix: separate the two runs, name the old checker, and say that the 2,480 is about enclosures.
- **m12. Control runs, and a stale file.** The false-margin run of (hi) also reached the depth limit of 150 (8,833,841 open boxes). Depth-limit boxes may be most of them, but the log does not separate the counts. "stopped at its budget" leaves this out. Also, `fuzz_co.out` is the same file as `fuzz_co_FIRST_46_false_alarms.out`, so a reader who opens it sees 46 "violations". Fix: report the depth limit. Point readers to `fuzz_co_seed3.out` and `fuzz_co_seed91.out`, and label the old file.
- **m13. What is shared with the verifier, and one rounding step.** (a) The list of things `check_margin_cert.py` shares with `verify_co.py` omits the two-term far bound and its box bounds, the far-point q-hat formulas, and the one-sided power bounds. (b) In `verify_co.py`, (1-g)/g has two rounded operations but only one outward step. This is safe: the constant used for ln 2 is 8.6e-11 (relative) below ln 2, and the missing rounding is about 2^-52. Every gamma end in the runs is also dyadic. Fix: complete the list, and state the reason for (b).

Formal status: "This subsection is waiting for its audit" needs updating, and it should say that fixes made after this audit are unaudited.

## 2. Hand proofs (task 1)

I checked each step by hand, and each identity from J itself (60 digits, derivatives of J; `hand/identities.py`, 150 random draws including tau = 0, tau = 1/2 and eta = 1; largest relative error 8.8e-59). That covers F_R, G_R, the units in eq:unitslow, E = -dF/du, N1, the eta-form (T1/T2), eq:Gell, the S2 form, X, and the far-point formulas in both orders.

- **Lemma 99(a).** The four products sum to 1 and their coefficients are <= 1, so Q1 <= 1. The C term makes it strict. Correct at tau = 0, eta = 1 and rho = tau eta^2.
- **L < 0** (this includes rho > eta): 1+rho-eta > 1-tau eta >= 1/2. Correct for (b) and (c).
- **eq:FRlow.** L >= 0 gives rho <= eta, so m1, -m2 >= 0. I re-derived both cases. The Bernoulli step needs only 0 <= kappa <= 1, so no step needs gamma > 1/2. Dividing by A^kappa is valid when the right side is positive. Otherwise F_R > 0 is needed, as stated. Without F_R > 0, 115,526 random points (floating point, tolerance 1e-9) violate it, all with kappa > 1/2.
- **(b)** Its equality case is right. **(c)** s^(1-2g-k) = s^(-g); delta < rho/(1+rho); rho/(1+rho) and v - v/(2(1+v)) both increase; the value at v = 1/2 is 1/3. The delta < rho s case is strict because delta > 0. In the delta >= rho s case the bound is gamma/2 > gamma/3.
- **Reduction to eq:strip.** At rho - tau eta^2 = 1/29, (a) is still strict because kappa > 29/32. At gamma = 3/32, (c) is strict and gives 1/32.
- **eq:farmargin.** It needs tau > omega, rho > 0 and C > 0, which all hold there. Exact rational checks with the actual doubles: 0.04165 > 1/32; for (hi), 0.2 > 1/8 at kappa = 1/2 (the worst case, because 0.9 - 1.65 kappa decreases) and also at gamma-bar. Rounding is covered.
- **eq:twocase.** H = a l < 1; H^gamma in (0,1); gamma 2^(kappa/gamma) decreases for gamma < ln 2, and is 76.195 at 3/32. Non-negative T1 and T2 suffice for both bounds.
- **Largest saddle.** For gamma < 1/2 the argument needs no bound on rho (R_tau is analytic on (0,1], tends to 0 at 0, and C > 0). For gamma >= 1/2 and rho >= tau eta^2 it is not needed (m5 asks for that to be said).
- **Lemma lem:threeparts.** It applies with s_low = 1 - D l, since D l < 1.3 * 0.74 < 1 and every saddle has z < D.
- **Cases.** Closed regions meet at g1, e1, e0, s2, D, U, 1, B = 1/16, u = 7, z = 2, a = 4l and gamma-bar. gamma = 1/2 is in (hi). At gamma = 3/32, and at rho - tau eta^2 = 1/29, the hand bound applies. e <= e0^(-1/2) < E0, and 0.143 > 1/7 as doubles. No gap found.
- **N1 and N5 when omega >= tau.** Their boxes cover gamma <= 3/32 and omega <= e0. Every saved label is 2 (451 and 1), and none is 5. N1's test does not use tau. In N5 the only use of omega > tau is the skip, which no saved box uses. My re-proof of both never assumes omega < tau.

**Statement against proof.** The margins, strictness and edges match. The only difference is the incomplete list of sets (m5).

## 3. Code review (task 2)

I read `verify_hi.py`, `verify_lo.py`, `verify_co.py`, the parts of `cap/` they use, `cert_co.py`, `check_margin_cert.py`, `fuzz_co.py` and the make scripts. For `fuzz_hi.py` and `fuzz_lo.py` I read only the changes to them in `make_lo.py`, plus part of `fuzz_hi.py`. I did not read `cert_hi.py` or `cert_lo.py`.

- **Thresholds round the right way:** kappa/4 is rounded up twice; M (sup eta)^(2 inf kappa) and M (sup l)^(2 inf kappa) are upper bounds (bases <= 1, exponent rounded down, capped at 1, product rounded up). The two-case constants are lower bounds (see m13b). Division by a^2 uses its upper bound.
- **Skips** use one bound on the whole box and strict comparisons, so closed edges stay. Each condition excludes only points outside the claim. Clipping and 1 - x affect only invalid points. Coordinates are global functions of the point.
- **f_lower and single powers:** correct for every coefficient sign. If an end of the Q interval is 0 and the limit could be -inf, the code returns -inf. The tau step is affine with non-negative weights, so checking both ends is enough.
- **NaN/inf:** invalid values become -inf or fail every ">" test. `np.fmax` is applied only to NaN-safe values. Division by an interval reaching 0 gives the whole line. The logarithm is the corrected one.
- **Boxes touching gamma, l, e, a, r, z or s = 0** are sound: each power is bounded at a positive end or the bound is -inf.

## 4. Independent proof (task 3)

**What it proves.** Everything Theorem 102 needs from computation for gamma <= gamma-bar, on both sides of rho = tau eta^2, with the same margins. It does not restate Propositions 100 and 101 with the paper's constants; section 5 covers them box by box.

**How it differs from the authors' proof**
- Own rounding, exp and log. The log is an untrusted guess, corrected with the rigorous exp.
- With p = (1-s)/s, **R_tau rho^gamma = f(p) has no power of s**, so a saddle needs f'(p) >= 0. This gives three quadratic forms in (s, 1-s), intersected with a second form.
- No-saddle regions use one projective chart, eta = N(1-theta), 1-s = N theta. It has no separate 1/u or 1/z chart.
- The low/high coordinate charts, and all split points except the shared values kappa/4, 1/4 (corner of gamma <= 1/2), gamma-bar, gamma = 1/2, 3/32, 0.74 and 0.0345, differ. For gamma <= 1/2: gamma = 1/8, omega = 13/128, eta = 5/64, s = 27/64, far limit 6. For gamma >= 1/2: eta = 1/4, far limit 5/4, and the corner v <= 0.3 kappa, which contains the paper's corner. In the strip: e <= 3.14, D = 1.34, U = 2.5.
- It proves that there are no saddles with omega <= 13/128 for **every** tau (except where the far bound takes over: gamma >= 1/8, eta < 5/64, u >= 6). One proof serves both sides of rho = tau eta^2.
- Far points in the strip use one bound instead of eq:twocase, by weighted AM-GM. For T1, T2 >= 0 and every H > 0, H^gamma T1/a^2 + gamma H^(-kappa) T2 >= kappa^(-kappa) T2^gamma (T1/a^2)^kappa >= T2^gamma (T1/a^2)^kappa. There are no cases and no bound on H.

**Result** (`ind/out2/ALL.txt`, `ind/totals.out`): **24 of 24 cases PROVED, no open box, and in every case an exact count shows the boxes' volumes add up to the whole starting box.** 133,375,514 certified boxes; 1,199,530,012 evaluations; depth 75 at most; about 30 minutes of elapsed time with 6 threads (1,783 s from the run logs, which includes some time asleep). Boxes are not saved, so checking means rerunning it. Source hashes are in `out2/versions.txt` and match the files.

**Rebuild and run** (iv.hpp, eval.hpp, prove.cpp, build.sh and run_all.sh in one folder; macOS/arm64, Apple clang 21.0.0; no random numbers):

    cd /HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/ind
    bash run_all.sh 6 NEWDIR        # builds NEWDIR/prove, runs all 24 cases, then prints the number proved (24)
    # one case:  bash build.sh prove.cpp prove && ./prove H 6 1 100000
    # flags: clang++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -pthread

**Tests of my code**
- Arithmetic: 800,000 checks against exact or 60-digit values, no violation (`./test_iv 1 200000 | python test_iv.py`).
- Prover: 221,447 points in the regions (seeds 1 and 2) compared with 50-digit values, using charts and formulas typed again: 201,586 no-saddle bounds, 46,500 X bounds, and the labels. No violation. K1's and K2's bounds were checked too, but are not in those counts. (`./fuzz SEED N | python fuzz.py`; N = 3000 for seed 1, 12000 for seed 2.)
- Margin controls (`ind/controls.out`): P proves 0.36 and not 0.375 (smallest value found there: 0.3702). C proves 0.05 and not 1.6. R does not prove 0.10. **R also did not prove 0.07 within 200 million evaluations**, although the smallest value found (on the paper's slightly smaller square) is 0.0933. That is inconclusive, and the needed 1/32 was proved. The controls that were not proved stopped at their budgets, which does not show that those claims are false.

**Shared with the authors' proof:** the model, units, X formula, Lemmas lem:coop, 99, lem:threeparts and the argument behind eq:farmargin; the idea of branch-and-bound with a "no saddle, or X large" test; the corner size kappa/4 and the N1/K coordinates (v in place of u); the plan for the strip (units of sqrt(rho), square/cross/far, T1 and T2); checking both ends of the tau-interval; "collapse one side to its midpoint" as the rule for choosing cuts (this affects speed only); and the computer. Some ideas also appear in earlier audits: omega/tau as a coordinate, and one end of the larger of alpha, beta. I read their descriptions in the paper, but not their code. Neither program is formally verified. Cutting at eta = 1/4 and 5/4 uses the eq:farmargin argument with my constants (0.04232 > 1/32 and 0.175 > 1/8, checked exactly).

**Failed or stopped first attempts (all kept).**
- `old/prove_v1`: one omega <= omega_0 case covered all gamma, with no E test. It did not finish, because T vanishes at gamma = 1/2 as s -> 0 or eta -> 0. I added the E test, split the case at gamma = 1/8 and left out the points the far bound covers. That run's output was only shown on screen, not saved.
- v2 and v3: A, B, E and H in raw units (N = 1), plus poor cutting rules. Rule 0 covered only 1.8% of a part of A in 30 million evaluations. I stopped those runs, so `out1/` is incomplete. The final version uses units of eta and cuts the dimension whose collapse helps most. Output of these tests was shown on screen but not saved.
- The first label check was also in raw units. I stopped it with no failure reported (`labels/relabel_all_FIRST_stopped_rawunits.out`), and the final one uses units of eta.
- I stopped processes of my own only, by name. The computer also slept during the audit (it was on battery; I did not change power settings), so some run times are inflated (one 7-second run took 937 s by the clock).

## 5. Saved certificates, reruns and attacks (tasks 4 and 5)

**Hashes.** SHA256SUMS and SHA256_runs pass in both folders (117 and 19 lines in SHA256_runs).

**Filling.** `labels/tile.py` rebuilds a bisection tree for each run from the saved boxes by exact comparison, and it needs every leaf to equal its node. **67 of 67 runs fill their logged starting boxes exactly.** `labels/roots.py` compares the roots with a list I typed from the paper: all match, and the gamma cuts join up. Label totals equal the table. Depths 81, 57 and 44 match.

**Labels.** **49,416,276 of 49,416,276 re-proved, 0 failures** (`labels/relabel_all.out`): 38,670,606 directly and 10,745,670 after cutting (13,174,759 cuts, at most 13 deep). F_R <= 0 was never used. The re-proof uses my formulas in the paper's charts. Label 6 is checked only with the cooperative bound. Q1 and Q2 use AM-GM instead of eq:twocase. N1, N5, T1 and T2 do not use omega < tau. A piece with no valid point passes, whatever its label. Charts and region conditions are necessarily shared.

    cd /HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/ind && bash build.sh relabel.cpp relabel
    PY=<scratch>/auditP/venv/bin/python
    $PY -I -B relabel.py . 2
    cd ../labels; $PY -I -B tile.py 0 2 > tile_0.out; $PY -I -B tile.py 1 2 > tile_1.out; $PY -I -B roots.py
    # the last line writes over the saved outputs: copy labels/ first to keep them

Label controls (`labels/controls_labels2.out`; wrong labels on up to 400 boxes from each of 6 runs): "no check needed" was rejected for 1,794 of 1,815. The other 21 (16 in P1, 5 in K) passed only after cutting. Sampling found no valid point in any of them (400,000 points and all corners per box, `labels/empty_check.out`), so they appear to be truly empty. Swapping (NS) and X is not a clear test, because both can be true. (NS) was rejected for 197 of 1,188, and X for 390 of 1,189. `controls_labels.out` is from a later call of the same test on another list of runs, started with the margin controls; I did not use it.

**Reruns.** **19 frozen runs, 7,681,353 boxes, identical byte for byte** (arrays and .npz files, `rerun/cmp.out`): all nine co runs, hi_K, hi_C1, hi_B1_10 (the largest hi run), hi_B2_07, lo_N1, N2, N3, N5, lo_A3_4 and lo_B1_0. Commands: `bash rerun/rerun.sh`, then `$PY -I -B rerun/cmp.py`. I did not rerun the largest run, lo_A3_0 (4,327,839 boxes).

**Attacks** (`attack/attack.py` with seeds 1 and 101, two starts each; `attack/attack2.py 7`). **No counterexample.** For items 1 and 2, the best points were recomputed at 60 digits. The far-region search, the hand-inequality tests and the real-configuration tests are floating point only. These are the smallest X/(S gamma) found, so they are upper bounds on the true minima. Unless marked, the C term is included.

1. Smallest values, by range:

| range and set | found | proved | paper |
|---|---|---|---|
| strip, cross | 0.370238 | 1/32 | 0.37 (P, no C) |
| strip, square R (D = 1.3) | 0.093295 | 1/32 | 0.093 (no C) |
| strip, far region Q: no C term / with C | 0.830747 / 0.830907 | 1/32 | 0.83 (no C) |
| gamma < 3/32, rho close to tau eta^2 on both sides (within 10%), cross | 0.320608 | 1/32 | - |
| gamma < 3/32, rho - tau eta^2 >= 1/29, whole square, any s with F_R > 0 | 0.034486 | 1/32 | - |
| rho >= tau eta^2, 3/32 <= gamma < 1/2, min <= s | 0.055020 | 1/32 | - |
| rho < tau eta^2, gamma <= 0.12, cross | 0.233467 | 1/32 | 0.2335 (gamma <= 0.1) |
| rho < tau eta^2, gamma <= 0.12, square [0.43,s]^2 | 0.060567 | 1/32 | 0.0460 on [0.4,s]^2 |
| rho < tau eta^2, gamma in [0.12,1/2], min <= s | 0.045417 | 1/32 | 0.042 (limit 0.042858, m1) |

2. rho < tau eta^2 and min <= s, at fixed gamma. The first value is X/(S gamma); the second is X/(S gamma kappa), where the theorem proves more than 0.25. 0.5: 0.246429, 0.4929. 0.55: 0.237419, 0.5276. 0.6: 0.225913, 0.5648. 0.7: 0.193339, 0.6445. 0.8: 0.143430, 0.7171. 0.9: 0.073458, 0.7346. 0.95: 0.034728, 0.6946. 0.96: 0.027221, 0.6805. 0.99: 0.0061940, 0.6194. 0.999: 0.00059381, 0.5938. These agree with the paper's values. At 0.5, 0.7 and 0.9 the point is only on G_R = 0 up to optimiser rounding, as the paper says.
   **The general search (attack.py) was poor near gamma = 1:** it returned 7.8 kappa and 9.5 kappa where 0.69 kappa is known, so it is no evidence there. (The second seed did reach 0.6876 kappa, at gamma = 0.957.) It also missed the known minimum for gamma in [1/2,0.95]: it stopped at 0.50 kappa. The list above is from the targeted search.
3. **Lemma 99.** (a): smallest slack 1.6e-16 in the optimised search. At that point gamma is about 5.5e-17 and s = 6.7e-16, so this tests the bound only near a corner where it vanishes. (b), whole square: X/(S gamma)/gamma >= 0.5000037 (proved > 1/2). (c): 0.500011 (proved > 1/3).
   4 million float draws: eq:FRlow at 3,856,942 points with F_R > 0, no violation (smallest relative slack 1.1e-16); its second part 2.2e-7; eq:farmargin without the C term at 1,323,888 points, smallest relative slack 6.8e-7; eq:twocase, smallest ratio 1.157; AM-GM, smallest ratio 1 + 1.3e-15. (a), (b) and (c) also held at the sampled points where their hypotheses did.
4. **Real configurations.** 12,267 configurations (from 25,000 parameter draws) with their actual saddles and K_x; 91 have several saddles, all with gamma >= 1/2. This is float only: the saddles come from a grid, and K_x from 300 points in each order. Smallest value / required margin: gamma < 3/32: 7.64 (rho < tau eta^2, value 0.2388) and 12.07 (rho >= tau eta^2, 0.3771); 3/32 <= gamma < 1/2: 8.24 and 11.72; gamma >= 1/2: 2.04 and 3.39; several saddles: 2.15 and 7.81. (The two-value pairs are for rho < tau eta^2 and rho >= tau eta^2, in that order.) No violation.

Small l, small gamma, gamma near 1/2 and 0.95, and both sides of rho = tau eta^2 were all included.

## 6. Numbers and claims (task 6)

These match the saved files: every count in Table tab:marginruns (all 67 runs), 0.68/0.50/0.01 hours, and the runs-at-once counts. Also 237,939 sampled boxes, 3 failures and 17,706; 14/17/22 cuts; 7.4e-4, 3.8 and 1.3; 2,480. Also 73,449/94,008/235,636; 7,069 and 4.6e-59; 27,480 (see m6); 216; eight points with F_R < 0; 46; 1,200 relabelled boxes; 0.51 gamma; 3.1/4.2/8.7 budgets; 0.093/0.37/0.83; 3e-5; about 0.02 at gamma = 0.08; eta about 0.109 as the smallest at gamma = 0.12 (only its link to the limit is wrong, m1); 0.69 kappa; gamma 2^(kappa/gamma) > 70; Python 3.12.14 (recorded in both sweep.out files, not the per-run logs). The installed environment has NumPy 2.5.5 and mpmath 1.4.1; the logs record neither.
The numbers 571 and 2,002 have no saved output to check (the text says so). For the two examined boxes, the error is in dbg_cert.out. See m10.

I grepped the rest of the paper for mentions of the theorem and margin, and compared the audited file with `pre_margin.tex`. The edits elsewhere (the "later parts" paragraph, "What it rests on" in the gamma <= 1/2 subsection, "Size of the margin", the first "what is proved" bullet and the final list) are consistent with the theorem. Table tab:ranges has the gap in m5.

## 7. Not checked

- **Theorem thm:allone (gamma > gamma-bar)** and what it rests on were not audited again. My attack tested only a few gamma there (0.96, 0.99 and 0.999), plus the general search and the real configurations.
- Lemmas lem:coop, lem:threeparts and lem:farlow, and the argument of lem:Cpos, were re-read (and the parts used re-derived). The finiteness arguments for gamma >= 1/2 were only read. I did not check other results.
- Both my programs assume IEEE arithmetic, the compiler and the hardware; `relabel.py` and the fill check also assume Python and NumPy. My prover saves no boxes. Everything ran on one computer, and nothing is formally verified. The second run of my full proof (a clean rebuild in another folder) has not been done.
- I did not rerun the other 48 frozen runs, including lo_A3_0. I did not rerun the authors' checks, fuzz tests, minima searches or controls; I compared their saved outputs with the text. I did not verify every software timestamp or the order of events, beyond the file dates I looked at.
- The searches are numerical, not proofs of minima. The random real-configuration test is coarse, especially for several saddles with gamma < 1/2, where it found none.
- I did not check the PDF (layout or page count), references, novelty, or parts of the paper unrelated to this subsection. No human has reviewed any of this.

## 8. Files

`hand/` identities; `ind/` independent proof, label checker, tests and controls (`out2/` is the final run; `old/` and `out1/` are the earlier attempts); `labels/` fill, root and label checks; `rerun/` reruns and comparison; `attack/` searches; `checks/` build scripts and constants. Software: Python 3.12.14, NumPy 2.5.5, mpmath 1.4.1, SciPy 1.18.1, Apple clang 21.0.0, arm64 macOS (Darwin 25.5.0). No SymPy.
All my files are in `audit_v11/`. I wrote nothing elsewhere in the project and deleted nothing. I overwrote or renamed some of my own files: rebuilt binaries, `ind/run_all.log` (the stopped run's log is now `run_all_out1_stopped.log`) and `labels/relabel_all.out`, whose first version I copied first.
