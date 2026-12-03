# Audit v12: "A sharper margin for gamma < 1/2"

Audited: `as_audited.tex`, SHA-256 `3fd1fda6…` (unchanged when the audit ended), and `sharp/`, `sharp/as_run/` and the N1 certificate. This is an AI audit. No human has checked it.
Everything ran on one computer (macOS arm64, 2 Dec 2026): Python 3.12.14, NumPy 2.5.5, mpmath 1.4.1, SciPy 1.18.1, Apple clang 21.0.0.

## Verdict

**No fatal or major error.** I found no error in lem:coopsharp, lem:smallomega, thm:onesaddle, prop:sharpreg, thm:sharp or prop:upper, and no case that the charts miss. There are 13 minor points: wording, rounding, stale text and misleading search claims. No proof uses any of them.

- **Independent proof: complete.** A separate C++ interval program proves everything that thm:onesaddle and thm:sharp need from computation, with margin 0.23. It also replaces N1. It checked 133,108,652 boxes, left none open and took **38.8 s** with at most 8 threads.
- **Stronger result, also certified:** margin **0.23341 for every gamma < 1/2**, and **at most one saddle for gamma <= 0.476** (the double).
- **Saved labels:** all **368,959,824** were re-proved, including all 359,664,127 in H, with **0 failures**. All 45 runs fill their starting boxes exactly.
- **Reruns:** 22 of the 45 frozen runs, including 3 H runs (24,798,754 boxes in all), gave identical arrays. Their logs match apart from the times.
- **Attacks:** no valid counterexample. One script bug produced false ones (section 4).

## 1. Findings

Fatal: none. Major: none.

### Minor (line numbers are those of as_audited.tex)

1. **min{0.23, (1-gamma)/4} is weaker than what is proved** (2376; thm:sharp, 6668; 6748; the note at 6261 suggests the same formula). It is true. But (1-gamma)/4 < 0.23 for 0.08 < gamma < 1/2, so there the formula gives less than thm:sharp proves: 0.15 instead of 0.23 at gamma = 0.4. The old formula did not have this problem, because 1/32 < (1-gamma)/4 for gamma < 1/2.
   *Fix:* "0.23 if gamma < 1/2, and (1-gamma)/4 if gamma >= 1/2" everywhere.
2. **"gamma <= 0.47" covers slightly more than is proved** (the theorem title, the paragraph heading, 6519, 6748). The proof is for gamma <= gamma_1 = 0.46999999999999997335…, so gamma_1 < gamma <= 0.47 is not covered. The body of thm:onesaddle and line 7159 are correct.
   *Fix:* "gamma < 0.4699…", "gamma <= gamma_1", or "gamma <= gamma_1 (about 0.47)". Or use the gamma <= 0.476 proof (section 3), which covers 0.47.
3. **"Such a configuration has exactly one saddle"** (6748). "Such" does not refer to anything, and a configuration with C > 0 can have no saddle.
   *Fix:* "a configuration with C > 0 and a diagonal saddle has exactly one".
4. **The text on multipliers is misleading** (before thm:onesaddle). It says q^(1+k), a^(1+k) and b^(1+k) "all worked". The search kept only parameters with saddle-type points, and only minima with f > 0. (UQ) has neither condition, and **it is false for a^(1+k) and b^(1+k)** (60 digits, `attack/mult_check.out`):
   - a^(1+k), gamma .35, tau .25, e 1.675, l .323 (omega .356, eta .541): an interior minimum at r = 0.0302616833, with value -0.60808 and second derivative +1.7906.
   - b^(1+k), gamma .40205664, tau .00430289, e 1.72832272, l .51727875 (eta .894): an interior minimum at r = 0.0348132400, with value -0.25544 and second derivative +0.04706.

   f > 0 at both points. I found no saddle-type point on a grid in r for either set of parameters, so neither contradicts the theorem or that search.
   *Fix:* state the search's restrictions, and say that only q^(1+k) is used and proved. (1+r)^(2+2k) also works. The independent proof uses it, and in a search its smallest gap was larger (0.216, against 0.154 for q^(1+k)).
5. **How much the C term matters is understated** (after eq:Xunits: "about 0.12 for gamma in [0.2,0.3]"). This is true for that range, but the optimiser missed much smaller values for larger gamma: `explore_sharp.out` has 0.257 for [0.3,0.4] and 0.139 for [0.4,0.5]. At tau = 1/2, eta = 1, G < 0 < F and (x,y) = (s,1), 50 digits give (`attack/extra2.out`):
   - gamma .4, rho .2111, s .838753: **0.0523739** without the C term, 0.2734904 with it.
   - gamma .47, rho .1869, s .838917: **-0.0070870** without it, 0.2688836 with it.

   *Fix:* "without it, X/(S gamma) can be about 0.052 at gamma = 0.4 and slightly negative at 0.47".
6. **"The bound is nearly attained" (lem:coopsharp) needs a qualification.** The ratio 1.0008 comes from a search over all gamma. At the natural corner (tau -> 1/2, eta -> 1, rho -> 1/2, C -> 0, then x,y -> 0), X/(S gamma) -> gamma/2, so the ratio is 3/(2(1+gamma)). This tends to 1 only as gamma -> 1/2. It is 1.0204 at 0.47 and 1.5 as gamma -> 0. I did not prove that this corner is the minimum at fixed gamma, and my searches for small gamma were poor.
   *Fix:* "nearly attained as gamma -> 1/2".
7. **Stale text on case (ii) and A3** (5816: "may never be needed. This is not proved, so the proof keeps A3"; related remark at 6471). Case (ii) of lem:threeparts needs both coordinates strictly between two saddles. thm:onesaddle rules that out for gamma <= gamma_1, and A3 is used only for gamma <= g_0 (g_1 in thm:margin).
   *Fix:* add a forward reference. thm:alllow and thm:margin need not change, but A3, and the square R for (eq:strip), are no longer needed for X > 0 or this margin.
8. **The SZ scaling is described wrongly** ("for SR and SZ … psi is replaced by …"). That formula is for SR only. SZ multiplies the unit-l form of G (eq:GJ, units (1,e,l)) by z^(2k), with l = (1-s)/z. The code is correct.
   *Fix:* describe the two separately.
9. **The comparison with the control's budget is understated** (H1, margin 0.2336). The 4x10^7 budget is smaller than what **12 of the 13** H1 runs used (all but H1_12, which used 34,883,731), not just the two largest. The closest comparison, H1_00 (gamma <= 0.01), used 376,249,942. It covered tau in [0, 1/2], while the control covered only [0.49, 1/2].
   *Fix:* say this. The conclusion that the run shows nothing by itself is right.
10. **The 60,000 draws are not recorded.** `explore_unique.out` does not give the command or the number of draws. I ran a copy of the script with 60000, and its output is identical (`checks/eu/`). So the number is right.
    *Fix:* save the command. Also say that the 6,000-point grid has p/l from 1e-9 to 1e9.
11. **"What it rests on" leaves out two hand proofs.** lem:coopmargin and eq:FRlow use steps from the proof of lem:Cpos, and eq:farmargin uses the proof of lem:farlow. The earlier subsection names both. The argument that there is a largest saddle could also be named directly.
12. **Small points in the scripts. None affects a result.**
    - In P, `c_a` replaces `s.lo` by max(s.lo, 1e-290). That would be unsafe if s.lo = 0, because (1e-290)^P is not small when P is small. It cannot happen: in P, s >= 1 - 0.2*4.7 = 0.06, up to rounding. Add a comment or assertion.
    - `check_sharp.py` has a counter `far` that is never updated, so its output says `far: 0`. The script does not test eq:farmargin, and the text does not say it does.
13. **Some rounding can be tightened.**
    - Values found for rho < tau eta^2 at 50 digits: 0.2542354 ([.12,.2]; paper .2543), 0.2610364 ([.2,.3]; .2611), 0.2582581 ([.3,.4]; .2583). These are only smallest values found. Update the first two or keep "about". The third is correctly rounded.
    - prop:upper proves the sharper statement that no constant >= 0.2335002 works.

## 2. What I checked by hand and in the code

**Formulas** (`hand/identities.py`, `identities_FIRST.out`). Starting only from J/S = C(rho x y)^g + tau Q1^g + (1-2tau) Q2^g + tau Q3^g, I compared these with 60-digit numerical derivatives at 395 random draws: eq:GJ and eq:Xunits in units (omega,1,eta), (1,e,l) and raw; F_R; f(p); psi; the SR form; both Q formulas, in both orders; and the AM-GM constant. The largest relative error is 1.1e-37, from numerical differentiation; where only exact formulas and first derivatives are involved it is at most 2.3e-56. The SZ form was checked by hand and through the label re-proof. These are high-precision numerical tests, not symbolic proofs. I also rederived the formulas by hand.

**Hand proofs.** I found no gap in any of these.
- *eq:FRlow.* (1-eta)(1-tau eta)-(2k-1)tau eta follows from rho >= tau eta^2. The sign of the right-hand side is handled, and F_R > 0 is needed exactly where the proof uses it. L >= 0 gives rho <= eta. Bernoulli's inequality needs only k <= 1.
- *lem:coopsharp.* If L < 0, or L >= 0 and delta >= rho s, then gamma/2 > gamma(1+gamma)/3 exactly when gamma < 1/2, so the bound is strict even when only ">= gamma/2" is known. Otherwise, delta < rho/(1+rho) and epsilon > 0 give the strict ">". The derivative 1-epsilon/(1+v)^2 is positive, and at v = 1/2 the value is (1+gamma)/3. tau = 0, tau = 1/2 and eta = 1 are included. At gamma_1 the bound is 0.23029….
- *lem:smallomega.* A/B <= 9/7, 81/49 < 1.66 < 8.9, the bracket expansion and c_2 <= 1 are all correct. The three cases cover omega <= e_0, including B = 1/16, u = 7 and eta = e_1. All 451 N1 boxes have label 2. They exactly fill [0,.5]x[0,1]x[0,.25]x[0,1], the hashes match, and no skip rule was used (`checks/n1.out`). N1 does not use omega < tau and covers omega <= tau as well as omega >= tau, for every gamma <= 1/2. The independent proof covers the same region without N1, with G > 0 and no condition on F. In my search of the corner, the smallest value of G/B^-k was 0.2006.
- *thm:onesaddle.* dp/ds < 0. Saddles, including degenerate ones, have f' >= 0. f is analytic and not constant, and tends to 0. The zero integral gives f' < 0 somewhere between the two saddles. So psi has a negative interior minimum, where psi' = 0 and psi'' >= 0. lem:smallomega gives e < sqrt(10) < E_0, and SR gives r < 24, so UQ covers the whole interval. The K_x formula is its definition with s_1 = s_k.
- *thm:sharp.* I checked l = 1/5 (u_5 and d_5), e = 1, 1-low = 5l, z < z_0 < 5, omega = e_0, eta = e_1, rho = tau eta^2 (either side), low = 0 or high = 1 in the closed boxes, s near 0 (L, H and B include s = 0), both orders, and gamma_1 < gamma < 1/2. I found no gap. Q needs a <= 1 and r <= 1/5, which it has. eq:farmargin with M_0 gives more than 0.38, and it covers the whole set when u >= U. M_0 > 0.23. At gamma = 0.12 (50 digits), the limit is 0.0428581738. At x = y = 1e-4, I found points with F > 0 >= G and values near 0.04295.
- *Q bounds.* H^gamma/a^2 = r H^(-k) is exact, and the weighted AM-GM constant is k^(-k). The other two bounds use only the signs the text states. Dropping the C term is strict, because C > 0.
- *prop:upper, redone from J alone* (`checks/upper2.py`, 60-digit intervals with nilpotent arithmetic): C = 0.3158763636 > 0, R'(s) = -5.03263e-5 < 0, F_R = 0.3731816572, G_R = -5.032618e-5, and X/(S gamma) = **0.23350018082** at (s,1). For any set of saddles, s_1 <= s <= s_k, so (s,1) is in K_x.

**Code review** (`verify_sh.py`, `verify_lo.py` with `--margin 0.23`, and the `cap/` functions they use). I went through every item in the request: skip rules, threshold rounding, `pr`, `two`, `one`, `dec`, `f_lower`, clipping, `mix`, the C term, J > 0 implies G > 0, label 6, the three Q bounds, the UQ derivatives and signs, NaN and infinity, boxes touching 0, coordinates, starting boxes and the gamma cuts. I found no unsafe step that can be reached (see minor point 12).

**Numbers and files.** I added up tab:sharpruns again from the labels in the arrays, not from the logs (`checks/table_check.out`), and every entry matches. These also match the saved files: 3,319,629,050 evaluations, depth 90, 13.41 h, 1.68 h elapsed, 45 runs, 160,134 sampled boxes and 1,558 failures (all in UQ), 190,483/47/525/3,372 and 154,142/27,976 in `full_uq.out`, 213,853 fuzz points, 19,096/25,836/49,953, 3.6e-47, 1.0008, the 1,600 relabelled boxes, the control budgets and depths, the pilots (T1: 59,850,987 evaluations; Q1 and Q2 reached depth 150; P1 and P2 counts did not change after the first fix), 5e-324, 0.534 and the search minima. All 6 entries in `SHA256SUMS` and all 91 in `SHA256_runs` match, checked at the start and at the end.

## 3. The independent proof (`ind/`)

**Files.** `iv.hpp` (rounding, log, exp), `tables.hpp` (made by `gen_tables.py` at 400 bits), `model.hpp`, `small.cpp`, `cross.cpp`, `build.sh` and `run_all.sh`.

**How to run it** (use a new output folder):
```
cd .../ec2027/audit_v12/ind
bash run_all.sh NEWDIR 8 0.23        # small.cpp uses 4 threads, cross.cpp uses the 8 given
```
The recorded run is `out1/`: 14 of 14 parts CERTIFIED, **133,108,652** boxes checked, **66,554,333** certified (or needing no check), 0 open, 38.8 s. `out1/versions.txt` has the software versions and source hashes. The boxes are not saved, so checking it means running it again.

**Argument.** Any of these certifies a box: F <= 0, G > 0, J > 0, or X - M > 0. So does **X0 + th*C + la*G - M > 0** (or the same with J) for fixed th in [0,1] and la >= 0. At a saddle, C > 0 and G <= 0 (and J <= 0), so X > M. The natural bounds are tried first, then mean-value bounds (automatic derivatives, Baumann centre). Where a term is not smooth, it is replaced by its lower bound on the whole box. Everything is affine in tau, so both ends are used with the same th and la.

1. **omega <= 0.1, gamma <= 1/2 (this replaces N1, T1, T2 and the u >= 7 argument).** Put m = (1-s)/(eta s), a = omega+2m+m^2 and b = omega+m^2.
   - The (1-2tau) bracket is k(1-eta omega) - omega + m[k(3-2 eta omega)-1] + (2k-1)m^2 >= 0.35 > 0 **by hand**, for every m.
   - The tau bracket is 2k(1+eta m)[(1-omega)a^(-1-k) - omega b^(-1-k)] + P[(1-eta)a^(-k) + b^(-k)]. For m >= 1.02 it is positive **by hand**, because (a/b)^(1+k) <= (1+2/1.02)^2 < 8.77 < 9.
   - For m <= 1.02 it is affine in eta. Part W checks eta = 0 and eta = 1 in polar coordinates (3 variables, 1,767 boxes).
2. **No saddle far from (1,1), for gamma <= gamma_1 and omega > 0.1.** Part V22 covers r >= 22 (557 boxes). Part V6 covers l <= 1/8 and r >= 6 (1,455 boxes). In both, both tau brackets are positive.
3. **At most one saddle.** Part U uses the multiplier **(1+r)^(2+2k)** instead of q^(1+k), with r in [0,22]. It is affine in tau and in l, so all four corners are used (107,863,051 boxes).
4. **The cross, gamma <= gamma_1.**
   - R1, R2: rho >= 1/64, *raw* coordinates (gamma,tau,rho,eta,s,w,c). This one chart replaces both L and H and contains the tight point. It needed only **3,249,661 and 2,611,837** boxes, against 359,664,127 saved boxes in H.
   - P1, P2: l <= 1/8, 1-low <= 8l, with r <= 6 (8,803,837 and 5,832,125 boxes).
   - Q1, Q2: 1-low >= 8l (80,951 and 43,893 boxes). These use AM-GM or the third bound.
5. **gamma_1 <= gamma <= 1/2 and rho < tau eta^2, on {min <= s}.**
   - B1, B2: eta >= 1/4 (2,181,415 and 2,415,323 boxes).
   - C1, C2: eta <= 1/4, u <= 2.3 and max{alpha,beta} <= 2.3 (11,151 and 11,629 boxes).
   - Far points, by eq:farmargin: more than 0.469*0.75 - 0.531*0.5/2.3 > 0.236.
   - rho >= tau eta^2 uses lem:coopsharp, as in the paper.

**What it shares with the paper's proof:** the model, the formulas for F, G, J and X (G_b is written in a different way), p and r, the change of variable and the minimum argument, lem:coop, lem:coopsharp and eq:farmargin, the existence of a largest saddle, the splits at omega = 0.1 and gamma = 0.47, the idea of splitting the cross into P and Q, low = s w and the coordinates of B, weighted AM-GM and the third bound in Q, and using both ends of tau. It shares no code, rounding functions, logarithm or exponential with the paper. I had seen the audit_v11 file list and its description in the paper, but I did not open or copy its programs. Both proofs use IEEE-754 doubles on the same CPU and were written by AI.

**Stronger versions, all CERTIFIED with no open box:**
- `out2_M02334/`: all 14 parts with the double 0.2334, which is slightly below the decimal (133,885,098 boxes checked, 40.4 s). With gamma_1 = 0.47 this does *not* prove 0.2334 for every gamma, because lem:coopsharp gives only 0.2303 at 0.47.
- `ext_M02334_g0476/`: gamma_1 = 0.476 (the double, slightly smaller). W, V (r >= 27), V (l <= 1/8, r >= 7) and U (r <= 27) used 233,029,642 boxes (`all.out`). The ten X runs at **0.23341** used 37,525,558 (`all_M023341.out`). With lem:coopsharp (> 0.23418), eq:farmargin (> 0.243) and item 1's hand argument, this proves **X/(S gamma) > 0.23341 on K_x for every gamma < 1/2, and at most one saddle for gamma <= 0.476 (the double)**. So the best constant is between **0.23341 and 0.2335002**.
  To rebuild: in that folder, run `bash build.sh cross.cpp cross; bash build.sh small.cpp small`, then `./small W; ./small V 27 1; ./small V 7 0.125; ./small U 27 r 2e9`, and `./cross CASE 8 0.23341 3e8` for each case R1 R2 P1 P2 Q1 Q2 B1 B2 C1 C2. The recorded 0.23341 runs used 6 threads. Its only differences from the main source are G1 = 0.476 and R2 = 7.
- R1 and R2 also hold at 0.23345 for gamma <= gamma_1 (`R1_M023345.out`, `R2_M023345.out`). With everything else unchanged, this is not a 0.23345 theorem.

**Tests of this program** (0 violations in every test, including the first outputs):
- log and exp: 553,297 comparisons with 200-bit values. The largest errors were 20% (log) and 3% (exp) of the allowance.
- `cross.cpp`, 40 digits, seeds 5, 8, 77 and 78: 258,213 points, 1,808,224 natural bounds, 905,040 derivatives, 98,610 mean-value bounds, 40,241 constant replacements, and 218,071 tests of box results. Of these, 49,486 tested X > M at points with G <= 0 < F. Boxes were also sampled close to the tight points. In Q, only the box results were tested, not the individual bounds.
- `small.cpp`: 34,308 points.

**Negative controls.** None of these false claims was certified:
- R1 and R2 at 0.23346, and R1 at 0.2336. Each reached depth 200 and its budget of 3e7. A value of 0.2334564 was found numerically on R1/R2, and prop:upper proves the 0.2336 claim false.
- B1 and B2 at 0.247 (a search found 0.2349), Q1 and Q2 at 0.76 (found 0.7495), and P1 and P2 at 1.8 (found 1.7819). All reached depth 200 and stopped at their budgets. A symmetric search tested both orders but did not record a minimum for each order separately.
- U with multipliers a, b and 1. The runs for a and 1 reached depth 151. The run for b had 153 open boxes at depth 83 when its budget of 3e8 ran out. Minor point 4 gives counterexamples for a and b. For 1, this rests on float searches only.

P at 0.42, Q at 0.60 and C at 0.45 **were** certified. The searches found smallest values of 1.78 for P and 0.749 for Q. So these are true stronger claims, not failed controls. I have no false-margin control for C. `controls2.out` is a misrun: the shell passed the arguments as one word, so it tested 0.23. It is kept, and `controls3.out` is the intended run.

## 4. Saved labels, reruns and attacks

**Labels** (`labels/relabel.cpp`, `relabel.py`). Its formulas are the independent program's: derivative-based mean-value bounds, the other form of G_b, and jets that use the quotient rule and all four (tau, l) corners. It keeps the saved coordinates, so it shares the charts, the two Q bounds, psi and the label 6 formula. UQ has to use q^(1+k), because its labels are about that psi. In B and C, label 2 may use F > 0, as it does in `verify_lo.py`. A cut piece that contains no allowed point is accepted.
```
cd .../audit_v12/labels
clang++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -pthread relabel.cpp -o relabel
PY -I -B relabel.py 8 0 1 small > new1.out ; PY -I -B relabel.py 8 0 1 H > new2.out
```
The results are in `relabel_small_FIRST.out` (19 runs) and `relabel_H_all.out` (26 runs). Both are first runs.
- **368,959,824 of 368,959,824 labels re-proved, 0 failures.** 3,445,116 boxes were cut, at most **13** deep, using 378,588,368 evaluations. Mean-value bounds were used in 367,036,583 boxes.
- **45 of 45 runs fill their starting boxes exactly.** I typed the starting boxes from the text, with their own rounding. At each node, the program finds a midpoint that no box crosses. Every saved double must match exactly. The run names match the 45 expected ones, and the cuts join up: 0–0.01–…–0.44–0.47 and 0.47–0.48–0.49–0.5. T, SR, SZ, UQ, P, Q, L and C each use one gamma range.
- **Controls** (`controls_labels_FIRST.out`): in six runs (UQ, P1, Q1, L1, T1, C1), the filling check rejected a layout with one box deleted, one box shrunk or one box duplicated (18 of 18). I gave 3,131 boxes with other labels the label "needs no check". None of the 2,337 in UQ, P1, Q1 and L1 and none of the 494 in C1 was accepted. **2 of the 300 in T1 were accepted.** I did not look up those two boxes, but acceptance can be correct: in exact rational arithmetic, 491 of the 305,830 T1 boxes with label 2 lie entirely in omega s^2 + u^2 < 1/16 (`checks/t1_accepted.py`), so they need no check. When I gave all 305,830 the label "needs no check", 491 were accepted (`labels/t1_all5.out`), exactly that number. 300 boxes that need no check, in each of UQ and T1, were all accepted with label 2, as expected, because they contain no point that has to be checked. I did not use the swaps between (NS), X and "by hand" as clear tests, because more than one of them can be true.

**Reruns** (`rerun/rerun.py`, `rerun/compare.out`). I repeated all 19 runs outside H, plus H1_11, H2_06 and H2_12: 24,798,754 boxes. All 22 sets of arrays are identical bit for bit, and the logs match apart from the times. I did not rerun the other 23 H runs.

**Attacks** (`attack/`). Float searches: differential evolution, followed by Nelder–Mead in `attack.py`. The best points were recomputed at 50 digits. No valid counterexample.

Smallest X/(S gamma) found on the cross with G <= 0 < F, up to rounding. Where the 50-digit value of G is slightly positive, the point is just outside the constraint, so the value is a numerical limit, not a certified configuration:

| gamma range | rho < tau eta^2 | paper | rho >= tau eta^2 | paper |
|---|---|---|---|---|
| [0, .01] | 0.2334564 | .23346 on [0, .05] | 0.3764887 | .37340 on [0, .05] |
| [.01, .05] | 0.2357552 | (in the range above) | 0.3733795 | (in the range above) |
| [.05, .12] | 0.2438527 | .2439 | 0.3684736 | .36849 |
| [.12, .2] | 0.2542354 | .2543 | 0.3636720 | .36368 |
| [.2, .3] | 0.2610364 | .2611 | 0.3588581 | .35886 |
| [.3, .4] | 0.2582581 | .2583 | 0.3554164 | .35542 |
| [.4, .47] | 0.2507880 | .2465 on [.4, .5] | 0.3539239 | .3536 on [.4, .5] |
| [.47, .4999] | 0.2464445 | (in the range above) | 0.3535543 | (in the range above) |

(The paper's rho >= tau eta^2 values by range are from `explore_sharp.out`. The text gives only the last one.)

- **{min <= s}, gamma in [.47, .4999]:** 0.2348970 for rho < tau eta^2 and 0.2376243 for rho >= tau eta^2.
- **lem:coopsharp:** the smallest ratio found by the optimiser was 1.00502 (gamma .498) for gamma >= 0.47, and 1.0280 for [.1, .47] (there F was -3e-17 at 50 digits, so that is a limit). The paper's is 1.00078. The search for small gamma found only 3.0, so it was poor. The structured grid has at most 60,344 points for each gamma, and its smallest ratio is 1.4144.
  **False alarm:** `extra_FIRST.out` has large negative ratios (down to -853,774) because the script allowed tau < 0. That is not allowed. With that fixed (`extra2.out`), there were none.
- **lem:smallomega:** the smallest omega found at a point with F > 0 >= G was 0.1111111 (gamma near 1/2, the known 1/9), and 0.1202751 for gamma <= .47. In the stated region (B >= 1/16), for any sign of F, G/B^-k was always positive. The smallest value, 4e-17, is the expected G -> 0 limit at gamma = 1/2 and s -> 0. Only J shows positivity there. In the corner, the smallest value was 0.2006. I recomputed only the omega points at 50 digits.
- **Two saddles:** no example. 60 optimiser runs over five gamma ranges up to 0.4999, in linear and logarithmic coordinates, always gave a negative score. Scores can tend to 0 at the edge of the grid, so this does not measure how near a failure is. 320,000 random draws, half with gamma <= 0.47 and half with gamma in [0.47, 0.5], never had two separate sets with psi > 0. The grid has r from 1e-6 to 400, and many draws are at or near parameter edges. A few draws were skipped, and the script did not record how many. 97,206 settings with gamma <= .47 and 99,526 with gamma >= .47 had psi > 0 somewhere. These searches do not require f > 0, so they test more than the theorem. They used floats, so near-zero gaps were not checked at 50 digits. I did not separately build (s, C) pairs.
- **Largest values found for gamma <= 0.47:** r = 21.1279 (limit used: 24). In `attack.py`, z = 3.8464. An earlier float exploration (`ind/explore_rmax.out`) found 4.0825 (limit used: 4.7). So both limits leave room.

## 5. What I did not check

- Earlier results the subsection uses, beyond the steps and proofs named above. This includes lem:coop's uses elsewhere, thm:allone, Theorem thm:margin's other computations, and the claims about dynamics. I went through the parts of lem:coop and lem:threeparts that are used here.
- N1's labels one by one. I checked its file, its boxes' labels, its filling and its scope, read its code, and covered its region independently.
- A bit-for-bit rerun of 23 H runs.
- I did not rerun the authors' `check_sharp_cert.py`, `full_uq.py`, `fuzz_sh.py`, `controls_sharp.py`, `check_sharp.py` or `explore_sharp.py`, or their pilots. I read their saved outputs, and parts of the scripts. I did not check every older pilot script or the file history. The text fragments and the integration and edit scripts in `sharp/` were not audited line by line.
- The PDF's layout. I worked from the TeX source.
- Whether the compiler, CPU, NumPy, mpmath or my own programs are formally correct. Both proofs assume correct IEEE-754 arithmetic, and neither is formally verified. My error bounds for log and exp are short hand arguments in `iv.hpp`, plus the tests.
- Margins for each gamma, other sets than K_x (or {min <= s_k} for gamma >= 0.47), and uniqueness for gamma > 0.476, which is still only numerical evidence. I did not apply any correction to the paper.

## 6. How the audit was run

- **Files.** I wrote only in `audit_v12/` (plus the tool's own task output files), deleted nothing and used no network or subagents. A check found no file in `sharp/` or `margin/` changed after the audit began. One early `rerun/code` hash check says `sweep.py` is missing. That is because I did not copy it. All 6 files match in `sharp/as_run`.
- **Outputs that were not kept.** A few short debugging runs were only shown on screen: some `cross_dbg` runs, and the first U runs with multipliers q, b and r. (With q, U was certified with 8,256,441 boxes.) Their results are described here but not saved. Programs rebuilt under the same name replaced earlier binaries. Earlier sources are in `ind/old/`, except the 1-line debugging change in `cross_dbg`. The seeds are in the commands and scripts. `checks/upper.py` failed first. `upper_v1_failed.*` is a copy with the error, reproduced, and the corrected script is `upper2.py`. `checks/upper.out` is the first, failed output. Outputs marked `_FIRST` are first outputs.
- **Threads.** I aimed for at most 8 at a time, but briefly went over. An 8-thread P1 pilot overlapped with a 4-thread debugging run for a few seconds (up to 12 threads). Single-thread checks sometimes ran beside an 8-thread job (9). Memory use stayed low, with one large run loaded at a time.
- **Commands.** Commands not stored as scripts were typed in the session: the pilots, the fuzz loops, builds and reruns. The main ones are above. Fuzz: `PY -I -B fuzz.py CASE N SEED [near]`, with N = 1500 for seeds 5 and 8, 4000 for 77 and 3000 for 78. The near runs with seed 8 covered R1, R2, P1, B1 and C1. Seed 78 covered R, P, B and C, both versions. Other scripts: `PY -I -B fuzz_small.py`, `bash controls.sh`, `bash controls3.sh`, `PY -I -B attack.py 1 4`, `PY -I -B twosaddles.py`, `bash queue1.sh`, `bash queue2.sh`. Scripts that import from their own folder were run as `PY -I -B -c "import sys; sys.path.insert(0,'.'); exec(open('NAME.py').read())"`.
