# Audit A1: Sections 9 and 10 (`manuscript/sections_new.tex`)

Referee: hostile specialist (dynamical systems / monotone systems / singular perturbation). Date: 3 Dec 2026. AI audit only; no human has checked it.

Scope: the 9 new results in `sections_new.tex` (PDF numbering: Thm 9.1, Prop 9.3, Thm 9.4, Cor 9.6, Thm 9.7, Lemma 10.1, Thm 10.3, Thm 10.5, Lemma 10.6), and how they are used in the abstract, the Discussion and the remarks. Every formula was re-derived from eq. (Q), (J), (DX) and (X), and from the appendix proof of Lemma 3.1. Line numbers ("L") refer to `sections_new.tex` unless marked "ms" (`NONLINEARITY_MANUSCRIPT.tex`).

Numerical checks: an independent mpmath implementation of J is in `<scratch>/audit_nl/mymodel.py`; g and X are computed from it by numerical differentiation, not from the paper's closed forms. The scripts are in the same folder: `check1.py`, `check_e1.py`, `check_cov*.py`, `e1_fixed.py`, `e1_controls.py`, `check_quant.py`, `check_ghost.py`, `check_ssm.py`, `check_negC_W.py`, `check_negC_mp.py`.

## Summary

- **Fatal:** none. Every theorem, as stated, survived re-derivation, apart from one constant in Lemma 10.6.
- **Major (3):**
  - **M1.** The abstract and the opening of Section 10 claim more than Theorem 10.5 proves, and the claim is false numerically.
  - **M2.** The E1 interval certificate uses an mpmath interval primitive that does not always enclose the true value. A fix is verified.
  - **M3.** The abstract states the C < −τ result without its hypothesis, Assumption 4.1. The only evidence offered for that hypothesis (Remark 9.5) is wrong as stated.
- **Minor:** about 15, listed under each result.

---

## Theorem 9.1 (`thm:stripstart`): CORRECT

What was re-derived:
- (a) D = z g(z,z) < 0 on (0, q0), so 0 = ζ1. p1 decreases while p1 < q0, so the limit has first coordinate ≤ p1(0) < q0, and 0 is the only point of Z there.
- The contradiction for e_i < q0 is valid, since H_i(x) ∈ (e_i, 1) for x > e_i.
- (b) The top-edge field (ṗ2 = 0 because of the factor (1 − p2)²) extends C¹ to a neighbourhood of [x, a′] × {1}. The Q values given at L50 (own probability 1) are correct, and continuous dependence on initial data applies.
- Prop 3.4(a), then Thm 4.2(iii)–(iv), give 1 − δ ≥ H_N(x) ≥ H_i(x). So H_i(x) < 1 for every x > q0, and e_i ≤ q0.
- The last sentence (X > 0 and h < 0 imply g < 0) is the fundamental theorem of calculus in y. X is continuous up to y = 1.

There is no circularity: Theorem 4.2(i) is used only under its own hypotheses.

Issues:
1. *Minor, L27.* The hypothesis h(q0) = 0 is redundant. The hypothesis of (a) gives h ≤ 0 on (0, q0); with h > 0 on (q0, 1) and continuity, h(q0) = 0 follows. Theorem 4.2(ii) also forces it once e_i = q0 > 0. **Fix:** delete it, or note that it follows.

## Proposition 9.3 (`prop:edgeallC`): CORRECT

What was re-derived:
- V_x(x,1) and the risky term.
- The equation h = γ x^{γ−1} Ψ and the end values Ψ(0+) and γΨ(1) = g11.
- The monotonicity of Ψ: the sign of ρ − η, times the increasing function (ρ − η + η/x)^{γ−1}.
- Cases (a)–(c) and the formula for q*.
- The case ρ = η.

Numerical check: Ψ against an independent finite-difference g(x,1), for 40 random parameter sets with C ∈ [−2, 2]. Maximum relative error 3e−16 (`check1.py`). The formula for g11 also agrees.

Issues: none of substance. *Minor:* the intro sentence at L11 ("it is an up-crossing exactly when C < −τ") should add "when it exists".

## Theorem 9.4 (`thm:negC`): CORRECT (Remark 9.5 is wrong as stated)

What was re-derived:
- (a), case y < 1/(1+ρ). The three ∂_x Q_k are correct, including ∂_x Q_1 < −η(1−ρ)/(1+ρ).
- (a), case y ≥ 1/(1+ρ). The k = 3 term plus the risky term is at most (C+τ)γρ^γ x^{γ−1} y^γ. This uses Q3 ≥ ρxy and ∂_x Q3 ≤ ρy, and also covers ∂_x Q3 ≤ 0 because τ ≥ 0.
- The bound M0 for k = 1, 2 (with a1 + a2 ≤ 1).
- q0 ≤ q*.
- D → g11 at 1, analyticity of D, and finiteness of its zeros.
- The existence of a −/+ zero.
- (b) The first term of (X) tends to −∞.
- (c) Thm 9.1(a), then Thm 4.2(ii), then Prop 9.3, then Lemma 3.1.

For the example (γ, ρ, η, τ, C) = (½, 0.6, 0.3, 0.1, −0.2), my code gives q* = 0.0253164556962… = 2/79 and g < 0 on (0, 0.025] × (0, 1] (`check1.py`).

Issues:
1. *Minor, L117 and L150–151.* "(C×) fails whenever there is an interior saddle-type zero": by (a) there always is one, so the "whenever" is empty. Also, "s_k" at L151 is undefined (it should be σ+). **Fix:** "(C×) fails."
2. *Minor (wrong factual statement in a remark), L159–161.* "Grid checks support Assumption 4.1 with L° = {m ≤ 0.02} ∪ (0, 0.23]²" is **false**. X < 0 at points of W next to the re-entrant corner. Examples:
   - X(0.0201, 0.2301) = −9.97e−3;
   - X(0.02001, 0.23001) = −1.14e−2.

   Both values were computed with an independent mpmath model (`check_negC_mp.py`), and a closed-form grid (`check_negC_W.py`) agrees. The region X ≤ 0 is roughly {xy ≲ 0.0047}: at x = 0.02 it reaches y = 0.2371. The cited script `negC_example.py` never tests this L°. It reports only "max min(x,y)" over the points with X ≤ 0, and COMPUTATIONAL_AUDIT.md row 26 says "X ≤ 0 only for min ≤ 0.07", which does not support 0.23.

   **Fix:** use (0, 0.24]². On my grid, the minimum of X over W is then +0.0097, and D < 0 on (0, 0.828), so the square drains by Prop 3.4(b). Make the script actually test the stated L°.

## Corollary 9.6 (`cor:Czero`): CORRECT

What was re-derived:
- With C = 0, (Xlow) gives X ≥ γ(1−γ)(ρ − τη²) Q1^{γ−2} + γ²(1 + ρ − η) Q1^{γ−1} > 0. Re-deriving (Xlow) confirms that Q_k^{γ−2} ≥ Q1^{γ−2} and that the c_k collect to 1 + ρ − η.
- τ = 0 gives C = −τ, so h has no zero. τ > 0 gives at most a down-crossing, which Prop 4.10 rules out.

Issues:
1. *Minor.* ρ ≠ η is needed only when τ = 0. If τ > 0 and ρ = η, then h = γρ^γ τ x^{γ−1} > 0. Optional relaxation.
2. *Minor.* Finiteness of the zeros of D is assumed, but follows from analyticity exactly as in Thm 9.4(a): D is not identically zero because D → g11 or by its behaviour at 0. Optional.

## Theorem 9.7 (`thm:E1`): CORRECT WITH GAPS

Re-derived:
- **(a)** (qw′)′ ∝ (q+a)^{γ−2}(a + γq), and (1−q)w′ is decreasing.
- **(b)**
  - Q2 = 1 − x + ρxy, and V_xy = ρ[w′ + x(1 − ρy)|w″|].
  - ∂_y[y r′(xy)] = K[φ′(ρs) − φ′((1−ρ)s)].
  - φ″ = γ(γ−1)(q+a)^{γ−3}(2a + γq)/N_a < 0. I recomputed this from scratch.
  - So X > 0. The minimum of X on a 12×12 grid reaching 1e−6 from every edge is 0.163 (`check_e1.py`).
- **(c)**
  - g(0+,0+) = −w′(1) < 0.
  - The threshold is 0.75/(1 − √(0.35/0.85)) = 2.093 < 2.5.
  - D extends analytically.
  - D has a single zero, at 0.692621 (my code).
- **(d)** The formula for h matches direct differentiation of J. My root is q* = 0.0516459927; the script's dh is correct.
- **(e)** Thm 9.1(a)–(b) apply with q0 = q*: their hypotheses come from (b), (c) and (d). There is no circularity.

Issues:
1. **Major, proof validity of (d); certificate L10–11 of `code/e1_interval.py`; manuscript L227 ("outward rounding").** `(q+a)**(-iv.mpf(1)/2)` and `**(-iv.mpf(3)/2)` use mpmath's interval power with a non-integer exponent. That primitive does **not** always enclose the true value. On degenerate intervals [q, q], with a 400-bit reference, 6 of 40,000 evaluations returned an interval that missed the true value by about 1e−28 (`check_cov3.py`). For example, at q = 0.5554702368121877…, the upper end of the interval for q^{−1/2} is 6.9e−29 below the true value. The sign margins in the certificate are about 1e−4 or larger, so the conclusion is almost certainly right, but as coded the certificate is not a rigorous proof.
   **Fix (verified):** use `1/iv.sqrt(q+a)`, and its cube for w″. There were 0 failures in 20,000 tests, and the patched script certifies with the same box counts (70/78/64, 212 in total; `e1_fixed.py`). Better still, use Arb (python-flint).
2. *Minor, L193 and L228.* `mpf("0.0515")` = 0.051499999999999997 and `mpf("0.0518")` = 0.051799999999999999 (53-bit endpoints). Certified: q* ∈ (0.05149999…97, 0.05179999…99). The upper bound in the stated 0.0515 < q* < 0.0518 follows; the lower bound is short by 3e−18. **Fix:** use exact rational endpoints (`mpf(103)/2000` does not help at 53 bits; set `mp.prec` higher or use `iv.mpf('0.0515')` as an interval), or state the binary endpoints.
3. *Minor (controls).* The "deliberate-error control" (h > 0 on [0, 1]) fails on its first boxes, so it shows only that `certify` can return False. Sharper controls pass correctly (`e1_controls.py`):
   - "h < 0 on [0, 0.05166]" is rejected;
   - "h > 0 on [0.05164, 1]" is rejected;
   - the true tight claim "h < 0 on [0, 0.05164]" is certified.

   **Fix:** add these sharper controls. Also make the float cross-check against `model.py` assert instead of print, and drop `sys.path.insert(0, ".")`, which makes the result depend on the working directory.
4. *Minor.* Coverage is correct. Adjacent boxes share bit-identical endpoints. The last endpoint equals hi exactly in all three ranges; I checked `xhi + fl(1 − xhi) == 1` (`check_cov.py`).

## Lemma 10.1 (`lem:quant`): CORRECT

What was re-derived:
- dF/dσ = x[V_x + xV_xx − yV_xy].
- The identities d_k − y ∂_y d_k = −ε_k and x d_k − y ∂_y Q_k = ε_k t_k for all three k, with ε = (1−η, 1, 1).
- Σ a_k ε_k = 1 − τη.
- The two bracket bounds (−ℓ in both sign cases of w″), and x(σ) ≥ x.

Numerical check: 60 random parameter sets (power and Prelec weighting) give min Δ/(lower bound) = 1.028, with no violations (`check_quant.py`).

Issues: none. *Minor:* the symbol x is used both for the point and for x(σ) in the integrand.

## Theorem 10.3 (`thm:worst`): CORRECT

What was re-checked:
- Eq. (mdot).
- Monotonicity of m. It is actually C¹: by uniqueness, the diagonal cannot be reached in finite time.
- Ψ0 ≥ 0, and it vanishes only at (z̄, z̄), on K.
- The compactness bounds d(r) and δ(r).
- |m − z| ≤ s and (m − z̄)² ≤ (z − z̄)² + 3rs.
- The Taylor bound with R′(z̄) = 0.
- The absorption condition 3r0 Γ(1) B̂ ≤ c_Δ.
- m ∈ [z̄ − 2r, z̄ + r].
- The change of variables, valid for absolutely continuous monotone m by the area formula.
- The order of limits, ε → 0 and then r → 0.

Numerical check: z̄ = 0.4797593, C* = 0.5048845, R″ = −4.14746, κ* = 115.384, matching the text. √ε T at the diagonal start is 120.9, 117.2, 115.9, 115.56 and 115.44 for ε = 1e−4, …, 1e−8 (`check_ghost.py`).

Issues:
1. *Minor, L337.* Prop. 114 of the notes assumes that z̄ maximises R_τ on all of (0, 1). Assumption 10.2 only asks this on [m0, 1]. The *proof* of Prop. 114 uses only R′(z̄) = 0 and the window. **Fix:** say "the proof of Prop. 114", or restate it.
2. *Minor, L317.* The lower bound also needs the whole window below m1, that is r < m1 − z̄. The condition z̄ + 2r0 < √m1 does not give this, because √m1 > m1. It is harmless as r → 0. **Fix:** add r0 < m1 − z̄.

## Lemma 10.6 (`lem:cone`): CORRECT WITH GAPS

Re-derived:
- ∂_s f(z̄, 0, 0) = S z̄²(1 − z̄)²(a − β) < 0.
- f(z, 0, ε) = 0, so f ≤ −ks.
- (z − z̄)² ≤ (m − z̄)² + 5r1 s, using |m − z̄| ≤ 2r1.
- Δ ≤ c′s.

Issues:
1. *Minor (stated inequality not what the proof gives), L376 and L388.* The bracket is −k + k/4 + k/4 + k/4 = **−k/4**, not −k/2. Downstream, Phase 1 (L411–413) then has s ≤ 2θδ e^{−k(t−t0)/4} and λ = 8C1θ/k. Since λ → 0 as θ → 0, nothing else changes. **Fix:** either claim −k/4, or use thresholds of k/6 to keep −k/2.
2. *Minor, L380.* "In logits, d/dt ln p_i" is a mislabel: ln p_i is not the logit.
3. *Minor.* The lemma gives a differential inequality only while s ≤ θ0 δ. The forward invariance of the cone (s/δ is decreasing on its boundary) should be stated, since Theorem 10.5(c) and Phase 1 use it.

## Theorem 10.5 (`thm:dichotomy`): CORRECT WITH GAPS (statement fine; the claims made around it are not)

What was checked:
- **(a)** Compactness, the bound on time outside a neighbourhood, and finitely many excursions.
- **(b)** Transversal crossing plus continuous dependence. Monotonicity of m stops early crossings.
- **(c)** The cone dichotomy.
- **(d), Phase 1.**
  - The integrating factor δ̃ = δ e^{∫c} gives δ̃′ ≥ −SA⁺e^λ(ε + B⁺δ̃²); this is checked.
  - The comparison with u, which starts at δ0/2 ≤ δ̃(t0).
  - The arctan time.
  - δ♭/√ε → 0.
- **(d), Phase 2.** I checked m̌, the inequality (|a| + e)² ≤ (1 + η1)a² + (1 + 1/η1)e², the bound ε′ = ε(1 + O(ε)), and the hitting-time bound for m̌.
- **Order of limits.** First ε → 0 for fixed θ, η1 and r1, then θ, η1 → 0, then r1 → 0. This is legitimate, since the liminf does not depend on these parameters.

Issues:
1. **Major (overclaim, numerically false); ms L40 (abstract) and L252–253.**
   - The abstract says "every other start is delayed either by the full amount or by a bounded time". Section 10 opens with "each start's delay is either of full size or bounded."
   - The theorem covers only *tangential* starts. The non-tangential starts of (c), on the strong stable manifold, are left open at L362–365, and so is the equilibrium itself.
   - Those starts have neither behaviour. I located the strong stable manifold at p2 = 0.55 by bisecting the ε = 0 fate (p1 = 0.4102285488356; `check_ssm.py`). From that start, √ε T_ε = 59.41, 58.25 and 57.87 for ε = 1e−5, 1e−6, 1e−7, against κ*/2 = 57.69.
   - So the headline dichotomy is false on a curve of starts, and the value is the κ*/2 that the text calls unproved.

   **Fix:** restate both sentences as "every start below the ghost that approaches tangentially is delayed by the full amount; starts converging to (1,1) at ε = 0 by a bounded time; starts on the one-dimensional strong stable manifold (numerically) by half." Alternatively, prove the κ*/2 case.
2. *Minor, (c), L356.* δ(t) > 0 fails for p = (z̄, z̄), and s/δ is then undefined. **Fix:** exclude the equilibrium.
3. *Minor, (d), L407.* δ_ε(t0) can slightly exceed k/(4SA⁺B⁺) after the ε-perturbation. **Fix:** choose δ0(t0) ≤ k/(8SA⁺B⁺).
4. *Minor, (d), Phase 2, L427.* The second arctan should have a + sign: ∫_{−δ♭} gives + arctan(δ♭ √(B/ε′)). The printed version is a weaker bound that is still valid, so this is cosmetic.
5. *Minor, (a), L396–398.* The argument bounds the time spent outside U, but the excursion count needs the time spent outside U′. **Fix:** apply the c_{U′} bound to U′.
6. *Minor (non-uniformity), numerical paragraph L434–437.* "Every start has … > 0.9κ* or < 0.1κ* … as Theorem 10.5 predicts" is misleading. The theorem is pointwise in p, and the convergence is not uniform. At ε = 1e−6:
   - (0.47, 0.49) gives 46.3 = 0.40κ*;
   - (0.475, 0.485) gives 46.1.

   These values reach 10.7 only at ε = 1e−8 (`check_ghost.py`). The 21-point grid simply misses the intermediate band. **Fix:** say the grid happens to avoid it, and that intermediate values occur near the strong stable manifold at any fixed ε.
7. *Minor, L362–364.* That the non-tangential starts lie on the strong stable manifold is asserted. It follows from exponential convergence (ṡ ≤ −ks, and s ≥ θ0 δ), but give that one-line argument.

## Integration with the rest of the paper

- **Major (M3), ms L40.** "Under power weighting with a negative payoff coefficient below −τ, the exact starting point":
  - This omits that Thm 9.4(c) is conditional on Assumption 4.1, which is unproved for every C < −τ case.
  - The one numerical instance offered for it (Remark 9.5) has the wrong L° (see Thm 9.4, issue 2).

  **Fix:** add "assuming the drained-region hypothesis" (or similar), and correct Remark 9.5.
- *Minor, ms L40.* "We give an exact criterion" for edge starts: Section 9 gives necessary conditions (Thm 4.2(ii), Prop 4.10) and a sufficient condition (Thm 9.1), not an iff criterion. **Fix:** say "a sufficient condition that locates the start exactly".
- *Minor, ms L1182.* The open question "Can a boundary start on an edge when the dynamics are cooperative everywhere?" is now answered by Thm 9.7. "What do the basins look like when C ≤ 0?" is now partly answered by Cor 9.6 and Thm 9.4. **Fix:** update the Discussion.
- *Minor, ms L82–106.* The contributions list in the Introduction does not mention Sections 9–10.

---

## Addendum (3 Dec, later): Corollary 9.5 (`cor:negCexample`), which replaces Remark 9.5: CORRECT WITH GAPS

Statement: γ = ½, ρ = 3/5, η = 3/10, τ = 1/10, C = −1/5; Assumption 4.1 holds with L° = {min ≤ 1/50} ∪ (0, 7/20]² and U° = ∅. Certificate: `code/negC_H_interval.py` (71 boxes). Cross-check: `code/negC_H_crosscheck.py`. My scripts: `<scratch>/audit_nl/negC_H_audit.py`, `negC_H_sqrt.py`, `negC_H_pts.py`.

The logical chain was checked against Lemma 8.1, Prop 3.4(b) and Thm 9.4. All of it holds:
- **Hypotheses of Thm 9.4.** C < −τ, and ρ(1+C) = 0.48 > 0.27. q* = 0.3/11.85 = 2/79 (re-derived).
- **(S), own probability ≤ 1/50.** For y < 5/8, case 1 of the proof of Thm 9.4(a) applies for every own x. Re-checked: all ∂_own Q_k < 0, the risky term is < 0, and the argument also works at y = 5/8 exactly, where ∂_x Q3 = 0. For y ∈ [5/8, 1], P1 applies.
- **P1 for x ≤ 10⁻³.** The k = 3 term plus the risky term is at most (C+τ)γρ^γ(1+ρ)^{−γ} x^{−1/2}. This bound is decreasing in x because C + τ < 0, so evaluating it at x = 10⁻³ is valid on (0, 10⁻³]. This is the bound from Thm 9.4(a), case 2, and it needs only y ≥ 1/(1+ρ). The k = 1, 2 terms are enclosed directly, so the condition x ≤ ½ used in the theorem is not needed. One interval box suffices: the bound B ≈ −0.97.
- **(S), partner ≤ 1/50.** For g(y, x) with partner x ≤ 1/50 < 5/8, case 1 again applies for every own y ∈ (0, 1). This half of (S) is correct and analytic.
- **Lemma 8.1's other hypotheses.** D has finitely many zeros (Thm 9.4(a)) and at least one, and D < 0 below the smallest zero, which is greater than 2/5 > ε. Lemma 8.1 then drains the strip, which gives Assumption 4.1(i) for {min ≤ 1/50}.
- **Prop 3.4(b) with b = 2/5.** It drains (0, 7/20]², since M ≤ 7/20 < 2/5.
- **P3.** It covers the closure of W = {min > 1/50, max > 7/20} as [ε,1]×[ℓ,1] ∪ [ℓ,1]×[ε,1]. This is (ii). Since 0 ∈ Z and D < 0 near 0, (iii) holds. L° is a relatively closed lower set.
- **Thm 9.4(c)** then gives the curves from (2/79, 1).

The code matches the model:
- `g`, `T12` and `X` in the certificate match eq. (Q), the risky term Cγρ^γ x^{γ−1} y^γ, and eq. (X), including ϱ = (ρ − η², ρ, ρ) and c = (1 + ρ − 2η, 1 + ρ − η, 1 + ρ).
- At 43 points (40 random, plus (0.0201, 0.2301), (0.02, 0.35) and (0.999, 0.02)), every interval enclosure contains my independent mpmath value. My g and X come from finite differences of J, not from closed forms. The largest discrepancy between the interval midpoints and my values is 4e−16.
- A grid of the strip in my own model gives max(g(x,y), g(y,x)) = −0.030.
- The new L° fixes my earlier issue 2 under Thm 9.4: at x = 0.02, X ≤ 0 only up to y = 0.237 < 0.35.

I ran the certificate: CERTIFIED with 71 boxes, and both controls fail as they should.

Issues:
1. **Major for the rigour claim; the result is not in doubt. `negC_H_interval.py` L33–44.** The certificate uses the same non-enclosing mpmath primitive as E1 did: `Q**(gam-1)`, `Q[k]**(gam-2)`, `x**(gam-1)`, `y**gam`, `rho**gam` and `(1+rho)**(-gam)` are interval powers with exponent ±½ or −3/2 (see issue 1 under Thm 9.7). "Outward rounding" is therefore not literally true.
   **Fix (verified):** replace every power with `iv.sqrt`-based expressions (`1/sqrt(q)`, `sqrt(q)`, `1/(sqrt(q)*q)`). The patched copy, `<scratch>/audit_nl/negC_H_sqrt.py`, certifies with the same 71 boxes, and both controls still fail. `e1_interval.py` has already been patched this way, but this file has not.
2. *Minor (coverage), L85–86.* The box endpoints are 53-bit floats. `M(1)/50` = 1/50 + 4.2e−19, so P3's boxes start just above 1/50. The points of W with 1/50 < min < fl(1/50) (a sliver of width 4e−19) are not covered. The other endpoints are safe:
   - ylo = 5/8 is exact;
   - fl(7/20) < 7/20 enlarges the region;
   - fl(1/50) > 1/50 enlarges P1b;
   - xa is shared by P1a and P1b.

   **Fix:** start P3 at a float below 1/50 (for example 0.0199), or at the lower end of `iv.mpf(1)/50`.
3. *Minor (redundant step), L83 and the proof's "By (P1) and (P2)".* P2 is unnecessary. For z < 5/8 = 1/(1+ρ), case 1 gives g(z,z) < 0 for every own probability, so D < 0 on (0, 5/8) analytically. This also makes harmless the fact that P2's lower endpoint, fl(1/50), lies just above 1/50. **Fix:** replace P2 with this one-line argument (and then take b = 5/8 if wanted).
4. *Minor.* The module docstring says P1 covers "y in (0,1)", but the code certifies y ∈ [5/8, 1] and uses case 1 below 5/8. `P1c_spot` is a single-point spot check and proves nothing; the manuscript text describes this correctly. **Fix:** align the docstring.
5. *Minor.* `negC_H_crosscheck.py` compares six points by printing them, without asserting. It imports `model.py` from the working directory and treats the result as independent, although that model comes from the same project. Make it assert. My comparison above is genuinely independent and agrees.

## Status of the earlier findings in the current files (re-read 3 Dec)

- **Fixed:**
  - The abstract (ms L40) now says "a sufficient condition", conditions the C < −τ result on the drained-region hypothesis, and restricts the full-delay claim to tangential starts. This resolves M3 and the abstract part of M1.
  - Lemma 10.6 now states −k/4, and λ = 8C1θ/k.
  - `e1_interval.py` uses `iv.sqrt`.
- **Still open:** sections_new.tex L276–278 still ends "and that each start's delay is either of full size or bounded." This is false on the strong stable manifold (κ*/2, see issue 1 under Thm 10.5). It is the remaining part of M1.

---

## Addendum 2: Theorem 9.9 (`thm:negCuniform`) and Remark 9.10: CORRECT

Everything below was re-derived by hand. The numerical work uses my own implementation (`<scratch>/audit_nl/uni.py`), not the project's checker.

**Step 1.**
- **k = 3 plus risky terms.** The bound (C+τ)γρ^γ x^{γ−1} y^γ holds for **every** x, not only x ≤ ½. It uses Q3 ≥ ρxy and ∂_x Q3 = (1+ρ)y − 1 ≤ ρy (because y ≤ 1), and covers ∂_x Q3 ≤ 0 because τ ≥ 0.
- **∂_x Q2.** ∂_x Q2 = (1+ρ−η)y − 1 is at most ρ − η, with equality at y = 1. It is ≤ 0 if and only if y ≤ 1/(1+ρ−η).
- **∂_x Q1.** ∂_x Q1 = (1+ρ−2η)y − (1−η) lies in [−(1−η), ρ−η] on [0,1], and is ≤ 0 if and only if y ≤ (1−η)/(1+ρ−2η).
- **Definition of y₊.** The definition is correct. When τ = 0 the k = 1 weight is zero, so its threshold is rightly ignored.
- **The case 1+ρ−2η ≤ 0** is vacuous under the hypotheses: ρ > η gives 1+ρ−2η = (1−η) + (ρ−η) > 0. So the "(1+ρ−2η)⁺" and the corresponding clause in the proof are dead. This is harmless.
- **y₊ < 1** holds because ρ > η.
- **η < 1 always.** Since η < ρ < 1, the case η = 1 never occurs, and Step 2 needs exactly this.
- **Region y > y₊.**
  - The bound Q_k ≥ η(1−x)y for k = 1, 2 holds, with weights summing to 1 − τ.
  - Multiplying the pointwise inequality by x^{1−γ} y^{1−γ} η^{1−γ} (1−x)^{1−γ} gives exactly |C+τ|ρ^γ η^{1−γ} y (1−x)^{1−γ} > (1−τ)(ρ−η) x^{1−γ}.
  - Then x ≤ s/y, y^{2−γ} ≥ y₊^{2−γ} and 1 − x ≥ 1 − s/y₊ give (G\*).
  - All directions of inequality are correct, since 1 − γ > 0.

**Step 2.**
- **Forward invariance.** The region is symmetric, so both coordinates strictly decrease and the product decreases.
- **Interior limit.** The limit p^∞ lies in the closed region, where g < 0, so it cannot be a stationary point.
- **Limit with p₂^∞ = 0 < p₁^∞.** At y = 0, Q = (1−(1−η)x, 1−x, 1−x), all in (0,1). The derivatives ∂_x Q = (−(1−η), −1, −1) are all negative, using η < 1. The risky term vanishes because γ > 0. So g(x,0) < 0, and g is continuous at (x,0).
- **The mirrored case** uses agent 2's equation. It is correct.
- **D < 0 on (0, √s]** follows.

**Step 3.**
- **(Xlow).** Re-derived. It needs τη² ≤ ρ, which is assumed, and c_k ≥ 0 for k = 2, 3. It does not depend on the sign of C.
- **First term.** On W, (xy)^{γ−1} < s^{γ−1}, so the first term is > −|C|γ²ρ^γ s^{γ−1}. Dividing by γ gives exactly (X\*).
- **Monotonicity.** Both remaining terms decrease in Q1 (coefficients ≥ 0).
- **Q1 formula.** The expansion Q1 = 1 − (1−η)(x+y) + (1+ρ−2η)xy is correct.
- **Maximum of Q1 on {xy ≥ s}.** For fixed y the feasible x run over [s/y, 1], and Q1 is affine in x. At x = 1, Q1 = η + (ρ−η)y ≤ ρ. At x = s/y, AM–GM gives the second entry of Q̄, and Q1 ≤ 1.
- **η = 1** cannot occur; see above. **1+ρ−2η ≤ 0** cannot occur either.

**Step 4.**
- **(i).** L° = {xy ≤ s} is a relatively closed lower set that drains to ζ₁ = 0.
- **(ii).** This is Step 3.
- **(iii).** 0 ∈ Z, D < 0 near 0, and 1 ∈ Z by Theorem 9.4(a), so N ≥ 2 and ε₂ = −.
- **Finiteness.** D has finitely many zeros by Theorem 9.4(a).
- **Consistency check (not stated in the text).** h < 0 on (0, s] by Step 1 at y = 1, so q\* > s.

**Attempts to break it, all failed.**
- **Grid search.** 3,000 admissible configurations, 1,877 of them passing. A third had η within 10⁻⁶ to 10⁻¹ of ρ. The sample put extra weight on γ ∈ (0.001, 0.05) and (0.95, 0.9999), and on τ ∈ {0, ½}. For each configuration I took s at the lower end, middle and upper end of its window. Grids reached 10⁻¹⁰ from the edges and corners, and included the hyperbola xy = s itself. **No point** had g ≥ 0 on {xy ≤ s} or X ≤ 0 on {xy > s} (`uni_break.py`).
- **Optimisation.** Nelder–Mead from 24–25 starts, on 400 configurations including C within 10⁻⁴ of either end of the admissible interval.
  - The largest g on L° was −1.5e−11 (C ≈ −τ, η ≈ ρ).
  - The smallest X on W was +1.1e−6 (C ≈ −τ, s ≈ 6e−6).
  - Both are tight but of the correct sign (`uni_opt.py`).
- **Closed forms.** The closed forms of g and X agree with finite differences of J to 2e−15 at extreme parameters (γ = 0.999, τ = ½; γ = 0.01, τ = 0; η = 0.98ρ) (`uni_cf.py`).

**Remark 9.10.**
- **y₊ = 0.7.** Correct.
- **(G\*) at s = 0.007.** The sides are 0.024723 > 0.022590. Correct.
- **(X\*) at s = 0.007.** Q̄ = 0.889868, and the sides are 0.925820 < 1.041072. Correct.
- **The window.** It is [0.0056465, 0.0083679]. The text's "about [0.00565, 0.00832]" understates the upper end. *Minor:* write 0.00837.
- **Sample fractions.** An independent re-sample with the stated distribution (6,000 configurations) gave 55.5% overall, 17.7% in the fifth next to −τ, and 77.1% in the fifth next to the lower end. This is consistent with the stated 56%, 17% and 78% (`uni_frac.py`).
- **The 150-configuration and separatrix checks** were not re-run.

**Issues** (none fatal or major):
1. *Minor.* State that η < ρ < 1 implies η < 1, because Step 2 needs ∂_x Q1(x,0) = −(1−η) < 0. Delete the dead 1+ρ−2η ≤ 0 clauses, or say that they are vacuous.
2. *Minor.* Remark 9.10: the window's upper end is 0.00837, not 0.00832.

## Addendum 3: Lemma 9.11 (`lem:cusps`) and Corollary 9.12 (`cor:cusps`)

### Lemma 9.11: CORRECT

**Part (a).**
- **Positive brackets.** With ρ ≥ η² and 1+ρ ≥ 2η, every bracket (1−γ)ϱ_k + γc_k Q_k in (X) is ≥ 0. So X ≥ γ[τ(1−γ)ρ Q3^{γ−2} − |C|γρ^γ(xy)^{γ−1}].
- **Symmetry for X(y,x).** Q3 and xy are symmetric in (x,y). The discarded terms are ≥ 0 at every point, so they are also ≥ 0 for X(y,x). The bound therefore applies to X(y,x) as well.
- **Bound on Q3.** au² < x gives u < √(x/a), so Q3 ≤ ρx + u ≤ (ρ√x₁ + a^{−1/2})√x.
- **Bound on xy.** xy ≥ x(1−√(x₁/a)). This needs x₁ < a strictly; the statement says x₁ ≤ a, but the proof uses (1−√(x₁/a))^{γ−1}. *Minor:* say x₁ < a.
- **Exponent comparison.** The exponents are (γ−2)/2 versus γ−1, and the difference is −γ/2 < 0, so the first term dominates as x → 0. The ratio of the two terms is a constant times x^{−γ/2}, decreasing in x, so for small x₁ the bound is positive on all of (0, x₁].

**Part (b).**
- **Risky term.** It equals −|C|ρ^γ x^{γ−1}(1−u)^γ.
- **k = 3 term.** It is ≤ τρ((1−x)u)^{γ−1}, using ∂_x Q3 ≤ ρ and Q3 ≥ (1−x)u. The case ∂_x Q3 ≤ 0 is fine.
- **k = 1, 2 terms.** They are ≤ (1−τ)(ρ−η)⁺(η(1−x)(1−u))^{γ−1}. If ρ < η, both derivatives are negative on [0,1], so the terms are ≤ 0.
- **Comparison.** x ≤ au² gives x^{γ−1} ≥ a^{γ−1}u^{2γ−2}. Since 2γ−2 < γ−1, the risky term dominates.

### Corollary 9.12: CORRECT WITH GAPS (one minor logical gap; coverage slivers)

**Setting.**
- C + τ = ⅕ > 0, and g₁₁ ∝ 0.54 − 0.21 > 0.
- ρ > η and C > −τ, so Ψ is increasing with Ψ(0+) > 0, and h > 0 on (0,1) (Proposition 9.3(b)).
- **Theorem 4.2(v)** therefore applies: h has no zero at all. Correct.

**(C1).**
- The code's `lhs` equals τ(1−γ)ρ(ρx₁ + √(2x₁))^{−3/2}, which is the lemma's bound at x = x₁.
- The code's `rhs` equals |C|γρ^½ (x₁(1−√(2x₁)))^{−½}. Both match the text.
- The ratio is ∝ x^{−1/4}, decreasing, so checking x = x₁ is valid.
- 1.5900 > 0.4180 (re-run).

**(C2).**
- I checked d/du[|risky| − k3] < 0 on (0, 1/20]. Writing |risky| = A√(1−u)/u and k3 = B/√u, this needs A√(1−u) > (B/2)√u, which holds more strongly as u decreases.
- The k = 1, 2 bound increases in u.
- 1 − x ≥ 0.95 holds on this part of S, since there x ≤ u²/2 ≤ 1/800.
- 2.1354 > 1.2295 (re-computed by hand: 0.826 + 0.404).
- The code matches the text.

**(C3).**
- **Analytic part, x < 10⁻⁶.** It is valid: y ≥ 5/8, u ≥ 1/20, 1 − x ≥ 0.95. The value is −59.9.
- **Interval part.** Its boxes are [10⁻⁶, φ(u_hi)] × [u_lo, u_hi]. This is a superset of S on each strip, because φ is non-decreasing.

**(C4).** Case 1 of the proof of Theorem 9.4(a) needs only C < 0, so it applies here.

**(C5).** 25 + 19 boxes.

I re-ran the program: 111 boxes, CERTIFIED, and both controls fail.

**Coverage of W.**
- **W ∩ {x < 1/100} lies inside the cusp. Yes.** Since φ ≤ 1/20 and x < 1/100 < 1/20, the condition x > φ(u) forces φ(u) = u²/2 < 1/20. So x > u²/2 with x ≤ x₁, and (C1) applies, with a = ½ and x₁ ≤ a.
- **Mirror region.** For y < 1/100, the lemma with the roles exchanged gives both X(x,y) > 0 and X(y,x) > 0.
- **Remaining points.** Points with x, y ≥ 1/100 that are not both ≤ 1/5 are covered by (C5).

**Draining S.**
- **Agent 1** retreats by (C2) for u ≤ 1/20, (C3) for 1/20 ≤ u ≤ 3/8, and (C4) for u > 3/8.
- **Agent 2** retreats because its partner's probability is x ≤ φ ≤ 1/20 < 5/8, so (C4) applies with the roles exchanged. This holds for every own probability.
- **Forward invariance.** x falls and u rises, and φ is non-decreasing, so x(t) ≤ x(0) ≤ φ(u(0)) ≤ φ(u(t)).
- **The limit is (0,0)**, by the Step 2 argument of Theorem 9.9. That argument needs g(·,0) < 0 only for the agent whose limit is positive, and that holds because η < 1. It does not need the region to be symmetric.
- **L° is a relatively closed lower set.** (0, ⅕]² drains by Proposition 3.4(b) with b = 5/8.

**Numerical attack** (`mid_check.py`; grids reach 10⁻¹² from the edges and corners, and include the curve x = φ(u)):
- min X on W = +0.369, at (0.0508, 0.2008);
- max g(x,y) on S = −0.118;
- max g(y,x) on S = −0.455;
- just outside S for x < 0.01, min X = +1.63.

No violation.

**Issues:**
1. *Minor (logical gap).* Theorem 4.2 needs D to have finitely many zeros. Lemma 5.1 covers only C > 0, and the proof of the corollary never establishes finiteness. It is immediate: D is analytic on (0,1), D < 0 on (0, 5/8) by (C4), and D → g₁₁ > 0 at 1. **Fix:** add this sentence. It also gives 1 ∈ Z, which (iii) uses implicitly.
2. *Minor (coverage slivers, same class as before).*
   - The u-strips start at fl(1/20), which is 1/20 + 2.8e−18, while (C2) is proved only for u ≤ 1/20.
   - φ(u_hi) is computed with rounding to nearest at 53 bits, so the x-range can fall short of the true φ(u_hi) by one ulp.
   - Both gaps are trivially covered by the margins.

   **Fix:** use outward-rounded endpoints, or prove (C2) on u ≤ 0.051.
3. *Minor.* The zero of D is 0.73768 (my brentq), not 0.7375.
4. *Minor.* Lemma 9.11(a) should say x₁ < a.
5. *Minor.* The cross-check log covers 8 points against the project's own float model. My grid checks used an independent implementation and agree.

**No fatal or major issues in Addenda 2 and 3.**

---

## Addendum 4: Theorem 9.13 (`thm:miduniform`), Example 9.14, Remark 9.15

**Verdict:** Theorem 9.13 is CORRECT, with one minor gap in the proof: the (X\*) step when η > ρ. Example 9.14 is CORRECT. Remark 9.15 is consistent with the code. There are no fatal or major issues.

My scripts are in `<scratch>/audit_nl/`: `mid_uni.py`, `mid_break.py`, `mid_sep.py`.

### (1) The (Gc) reduction

I re-derived it.
- **The bound.** As in Lemma 9.11(b):
  g/γ ≤ −|C|ρ^γ x^{γ−1}(1−u)^γ + τρ((1−x)u)^{γ−1} + (1−τ)(ρ−η)⁺(η(1−x)(1−u))^{γ−1}.
- **Using x ≤ au² (so 1 − x ≥ 1 − au² > 0, since a < 1).**
  - x^{γ−1} ≥ a^{γ−1}u^{2γ−2}.
  - (1−x)^{γ−1} ≤ (1−au²)^{γ−1}.
- **Dividing by u^{γ−1} > 0** gives exactly the displayed inequality. The k = 1, 2 factor becomes (1−u)^{γ−1}u^{1−γ} = (u/(1−u))^{1−γ}.
- **Monotonicity in u.** The left side u^{γ−1}(1−u)^γ is a product of decreasing positive functions. On the right, (1−au²)^{γ−1} and (u/(1−u))^{1−γ} both increase. So (Gc) at u_m gives the inequality on (0, u_m].
- **u > u_m** if and only if y < 1/(1+ρ), where case 1 of the proof of Theorem 9.4(a) applies. That case needs only C < 0.

### (2) Coverage of W and draining of S (no cap)

**Coverage of W.**
- If xy < s and the point is not in (0,ℓ]², then max > ℓ, so min < s/max < s/ℓ = x₁. This holds even if ℓ² < s.
- The point is not in S (or σS), so min > a(1−max)². With x₁ < a, Lemma 9.11(a)'s bound applies:
  - u < √(x/a) ≤ 1;
  - Q₃ ≤ ρx + √(x/a);
  - xy ≥ x(1 − √(x/a)) > 0.
- **The ratio for (Kc).** With t = √x, the ratio of the two terms is a constant times t^{−γ}(1 − t/√a)^{1−γ}(ρt + a^{−1/2})^{γ−2}. I checked this. It is a product of decreasing positive functions, so (Kc) at x₁ is enough.
- **Mirror case.** The bound is symmetric, and the dropped brackets are ≥ 0 because ρ ≥ η² and 1+ρ ≥ 2η.

**Draining S without a cap.**
- **Agent 2.** The partner's probability is x ≤ au² ≤ a < 1/(1+ρ), so case 1 applies for every own probability. This needs no cap.
- **Forward invariance.** x falls and u rises.
- **Limit.** The Step 2 argument needs g(·,0) < 0, that is η < 1. This always holds, because η² ≤ ρ < 1. The text allows "η ≤ 1", but η = 1 is excluded by ρ ≥ η². *Minor:* say so.
- **Lower set.** S = {x ≤ a(1−y)²} is a relatively closed lower set.
- **The square.** (0,ℓ]² drains by Proposition 3.4(b), since D < 0 on (0, 1/(1+ρ)) and ℓ < 1/(1+ρ).
- **Finiteness and the top point.** D has finitely many zeros and 1 ∈ Z: D is analytic, negative on (0, 1/(1+ρ)), and tends to g₁₁ > 0 at 1. This is now stated in the proof.

### (3) (X\*) with ρ ≥ η² in place of τη² ≤ ρ

The swap itself is fine: ρ ≥ η² ≥ τη² because τ ≤ ½, so (Xlow) applies.

*Minor gap.* The proof says "exactly as in Step 3 of Theorem 9.9". That step used Q₁(1, y) = η + (ρ−η)y ≤ ρ, which needs ρ ≥ η. Theorem 9.13 allows η > ρ, for example ρ = 0.3, η = 0.5. Then Q₁(1, y) can reach η − (η−ρ)s > ρ, so that sub-step is false.

The conclusion Q₁ ≤ Q̄ still holds:
- η − (η−ρ)s ≤ 1 − 2(1−η)√s + (1+ρ−2η)s, because the difference is (1−η)(1−√s)² ≥ 0.
- Numerically, max(Q₁ − Q̄) over {xy ≥ s} is −6e−15 across 3,420 random configurations with η > ρ.

**Fix:** add this one-line inequality, or define Q̄ with max{ρ, η, …}.

### (4) (Kc) monotonicity

See (2). Correct.

### (5) The ρ = η case

- If ρ = η, then h = γρ^γ(C+τ)x^{γ−1} > 0, because C > −τ.
- For ρ ≠ η, Proposition 9.3(b) applies, since g₁₁ > 0:
  - if ρ > η, Ψ increases from Ψ(0+) > 0;
  - if ρ < η, Ψ decreases from Ψ(0+) > 0 to γΨ(1) = g₁₁ > 0.

  Either way h > 0, and Theorem 4.2(v) gives e_i = 0. Correct.

### (6) Example 9.14 (independent recomputation)

- x₁ = 0.0075 < a = 0.8 < 1/(1+ρ) = 0.833.
- ρ(1+C) = 0.16 > 0.12.
- u_m = 1/6.
- **(Gc):** 0.22361 > 0.08090.
- **(X\*):** Q̄ = 0.880865, and the sides are 0.57735 < 0.64402.
- **(Kc):** 1.29738 > 0.54337.

All values agree with the text.

The traced separatrix crosses y = 1 − δ at x ≈ 0.0229 for δ = 10⁻³ and x ≈ 0.00183 for δ = 10⁻⁴. These are about 23δ and 18δ, so the curve enters the corner and lies inside the cusp x > aδ². D's zero is at 0.9578.

### (7) Attempts to break it

I sampled 1,339 admissible configurations with extra weight on small γ and on γ near 1, including 70 covered cases with η > ρ. My own search over (a, s, ℓ) covered 500 of them. On each, I ran grids reaching 10⁻¹² from the edges and corners, plus the exact curve x = au² and points just outside it.

There were **no violations**: no g ≥ 0 on S for either agent, and no X ≤ 0 on W.

A first run reported 163 "violations", all at points just outside the curve x = au². They were my checker's error: those points lie in the square or in σS, not in W. With W masked correctly there were none.

**Remark 9.15.** The project's `uniform_mid.py` reproduces 22,976 admissible configurations, 46.1% feasible, and `find` returns None for the Corollary 9.12 example. This re-run uses their code, not an independent sampler.

### Issues

1. *Minor.* (X\*) step: the "Q₁(1, y) ≤ ρ" sub-step fails when η > ρ; the conclusion holds. Fix as in (3).
2. *Minor.* State that η < 1 follows from ρ ≥ η². Step 2 of the draining argument needs it.

**No fatal or major issues in Addendum 4.**

---

## Addendum 5: partitioned (Gc_j) in Theorem 9.13, Example 9.15, Remark 9.16

**Verdict:** Theorem 9.13 (generalised) is CORRECT. Example 9.15 is CORRECT. Remark 9.16 is reproduced.

There are **no fatal or major issues**. My scripts are in `<scratch>/audit_nl/`: `mid2.py` and `mid2_break.py`.

1. **The slopes d_k.** At y = 1 − u:
   - ∂_x Q3 = (1+ρ)(1−u) − 1 = ρ − (1+ρ)u;
   - ∂_x Q2 = (1+ρ−η)(1−u) − 1 = (ρ−η) − (1+ρ−η)u;
   - ∂_x Q1 = (1+ρ−2η)(1−u) − (1−η) = (ρ−η) − (1+ρ−2η)u.

   I checked these symbolically and numerically (residuals around 1e−16). Their u-slopes are −(1+ρ), −(1+ρ−η) and −(1+ρ−2η). All three are ≤ 0 because 1+ρ ≥ 2η, so each d_k, and hence each d_k⁺, is non-increasing.

2. **The new g bound.**
   - Each term a_k Q_k^{γ−1} d_k is at most a_k (lower bound of Q_k)^{γ−1} d_k⁺, since γ − 1 < 0.
   - Q3 = ρxy + (1−x)u ≥ (1−x)u.
   - Q2 = Q3 + η(1−x)y ≥ η(1−x)(1−u).
   - Q1 = Q2 + ηx(1−y) ≥ Q2. So the lower bound η(1−x)(1−u) is right for the k = 1 term too.
   - The weights τ, 1−2τ, τ are correct.
   - Multiplying by u^{1−γ}: the risky term gives |C|ρ^γ a^{γ−1}u^{γ−1}(1−u)^γ, using x^{γ−1} ≥ (au²)^{γ−1}. (1−x)^{γ−1} ≤ (1−au²)^{γ−1}. The k = 1, 2 factor becomes η^{γ−1}(u/(1−u))^{1−γ}. All correct.

3. **The piecewise argument.**
   - The left side, u^{γ−1}(1−u)^γ, is decreasing, so its minimum on [u_{j−1}, u_j] is at u_j.
   - On the right, (1−au²)^{γ−1} and (u/(1−u))^{1−γ} increase, so they are bounded by their values at u_j.
   - Each d_k⁺ is non-increasing, so it is bounded by its value at u_{j−1}.
   - All factors are ≥ 0, so the product bound is valid. Correct.
   - The claim "finer partitions only weaken the condition" is correct **for refinements**. On a sub-piece, the left endpoint value can only grow and the right bound can only shrink. Equal N = 16 pieces refine N = 1, so "every vector covered with N = 1 is covered with N = 16" holds.
   - Note that N = 8 does not refine N = 6 or N = 4 in general. The log's "N = 4 and N = 6 fail" is consistent with this.

4. **N = 1 reproduces the old (Gc).** At u₀ = 0, d₃ = ρ and d₁ = d₂ = ρ − η. Since τ + (1−2τ) = 1 − τ, the condition is identical. Numerically the two agree exactly for the Example 9.14 parameters.

5. **Example 9.15, independent recomputation.** Parameters: a = ℓ = 3/5 < 1/1.6 = 0.625, s = 1/500, x₁ = 1/300 < a.
   - (Gc_j) for j = 1, …, 8:

     | j | Left side | Right side |
     |---|---|---|
     | 1 | 0.4509 | 0.2652 |
     | 2 | 0.3109 | 0.2589 |
     | 3 | 0.2472 | 0.2347 |
     | 4 | 0.2082 | 0.1976 |
     | 5 | 0.1807 | 0.1493 |
     | 6 | 0.1599 | 0.0922 |
     | 7 | 0.1431 | 0.0539 |
     | 8 | 0.1291 | 0.0235 |

     These match the text to its rounding. The tightest margins are about 5%, at j = 3 and j = 4; that is ample for floating point, but an interval re-check is cheap if wanted.
   - Q̄ = 0.93939.
   - (X\*): 0.8660 < 0.9853.
   - (Kc): 4.2506 > 0.6973.

   A grid check of this drained set gives max g on S (both agents) = −0.095 and min X on W = +0.708.

6. **Break attempt.**
   - My own search found 250 configurations covered with N = 16 but **not** with N = 1, out of 1,408 tried. The sample put extra weight on τ near 0, τ = ½, small γ and γ near 1.
   - The grids reached 10⁻¹² from the edges and corners, and included the curve x = au² and points just outside it that lie in W.
   - **0 violations.** The worst values were max g on S = −1.4e−3 and min X on W = +2.9e−3.
   - The separatrix was not traced for these configurations. The theorem gives corner-to-corner curves once Assumption 4.1 holds, and that hypothesis is what the grids check.

**The η > ρ fix in the proof.** The new text uses Q₁(1,y) ≤ η + (ρ−η)s. Its difference from the hyperbola bound is (1−η)(1−√s)² + (2η−1−ρ)⁺s ≥ 0. I re-derived this in both sign cases of 1+ρ−2η; it is correct. This closes the Addendum 4 issue.

**Remark 9.16.** Re-running `code/uniform_mid2.py` gives:
- 22,976 admissible vectors;
- N = 1: 10,598 (46.1%);
- N = 16: 20,166 (87.8%);
- old but not new: 0.

The γ bins match the text. This is the project's code, not an independent sampler. My own sampler confirms that the N = 16-only region exists and is sound on grids.

**No fatal or major issues in Addendum 5.**

---

## Addendum 6: general Theorem 9.13 (free p, only τη² ≤ ρ), Examples 9.14–9.15, Remark 9.16

**Verdict:** Theorem 9.13 (general form) is CORRECT. Examples 9.14–9.15 are CORRECT, and their a-fortiori claims are valid. There are **no fatal or major issues**.

Script: `<scratch>/audit_nl/mid4_break.py`, with my own implementation of (Gc_j, p), (Kc, p) and (X\*), and closed forms validated earlier.

1. **Retreat without 1+ρ ≥ 2η, including η = 1.** Take a partner probability y < 1/(1+ρ).
   - ∂Q3 = (1+ρ)y − 1 < 0, and ∂Q2 = (1+ρ−η)y − 1 < 0.
   - ∂Q1 = (1+ρ−2η)y − (1−η):
     - if 1+ρ−2η > 0, it is < −η(1−ρ)/(1+ρ) < 0;
     - otherwise it is ≤ −(1−η) ≤ 0;
     - for η = 1 it equals (ρ−1)y < 0.
   - The risky term is < 0.

   g(x,0): the derivatives are (−(1−η), −1, −1) and the risky term vanishes. The k = 3 weight is τ > 0, so g(x,0) < 0 even when η = 1 or τ = ½. Correct.

2. **(Xlow) for any signs of ϱ₁ and c₁.**
   - The k = 2, 3 terms have ϱ = ρ > 0 and c > 0. Replacing Q_k by Q₁ ≥ Q_k lowers them, because Q^{γ−2} and Q^{γ−1} decrease.
   - The k = 1 term is kept exactly. Collecting gives (1−γ)(ρ−τη²)Q₁^{γ−2} + γ(1+ρ−η)Q₁^{γ−1}, with equality in the k = 1 part. So (Xlow) holds for any signs.
   - With τη² ≤ ρ and 1+ρ−η > 0, both coefficients are ≥ 0, so an upper bound on Q₁ suffices.
   - The Q̄ bound is valid for all η ∈ (0,1]. It was re-derived in Addendum 5, including the (2η−1−ρ)⁺ case. For η = 1, Q̄ = 1.

3. **Near the axes.**
   - The k = 2 bracket is positive (c₂ = 1+ρ−η > 0). The k = 3 bracket is positive; only τ(1−γ)ρQ₃^{γ−2} is kept.
   - The k = 1 bracket is (1−γ)(ρ−η²) + γ(1+ρ−2η)Q₁ ≥ −(1−γ)(η²−ρ)⁺ − γ(2η−1−ρ)⁺Q₁. Correct.
   - The penalty decreases in Q₁, so a lower bound on Q₁ suffices. Q₁ ≥ Q₂ ≥ η(1−x)(1−u) ≥ η(1−x₁)(1−r₁) = q₁, using x ≤ x₁ and u < (x/a)^{1/p} ≤ r₁ < 1.
   - **Mirror case** (small coordinate y): Q₂ is *not* symmetric, but Q₁ is. So use Q₁(x,y) = Q₁(y,x) ≥ Q₂(y,x) ≥ η(1−y)x ≥ q₁. The terms that were dropped or kept are symmetric (Q₃, Q₁, xy), and the dropped k = 2 term is ≥ 0 at every point. So the symmetry claim holds, but only via the symmetry of Q₁.
   - *Minor:* say "apply the chain to (y,x) and use Q₁(x,y) = Q₁(y,x)". As written, "Q₁ ≥ Q₂ ≥ η(1−x)(1−u)" read literally in the mirror case gives a useless bound, because Q₂(x,y) ≥ η(1−x)y is then small.

4. **A/B monotonicity.** Put t = x^{1/p}.
   - ρx + (x/a)^{1/p} = t(ρt^{p−1} + a^{−1/p}).
   - So A ∝ t^{γ−2}(ρt^{p−1} + a^{−1/p})^{γ−2}. This is decreasing: p > 1, and both exponents are negative.
   - B ∝ t^{p(γ−1)}(1 − t a^{−1/p})^{γ−1}.
   - A/B ∝ t^{γ−2+p(1−γ)} (ρt^{p−1} + a^{−1/p})^{γ−2} (1 − t a^{−1/p})^{1−γ}. All three factors decrease, the first because the exponent is < 0 if and only if p < (2−γ)/(1−γ).
   - So B/A increases, and B/A ≤ (B/A)(x₁) < 1. Hence A − B = A(1 − B/A) is a product of positive decreasing functions, and (Kc) at x₁ bounds every x ≤ x₁.
   - "First term exceeds the second" is implied by (Kc), because the penalty is ≥ 0. It is redundant (cosmetic).

5. **(Gc_j).**
   - Q₂ = Q₃ + η(1−x)y ≥ (1−x)u + η(1−x)(1−u) = (1−x)(u + η(1−u)). The k = 1 term uses Q₁ ≥ Q₂.
   - Multiplying by u^{1−γ} turns the k = 1, 2 factor into (1−x)^{γ−1}(u/(u+η(1−u)))^{1−γ}. Its derivative is ∝ η/(η+(1−η)u)² > 0, so it increases in u and is bounded by its value at u_j.
   - The left side u^{(p−1)(γ−1)}(1−u)^γ decreases, so it is bounded below by its value at u_j. Likewise (1−au^p)^{γ−1} increases, so it is bounded by its value at u_j.
   - d₃ and d₂ decrease (slopes −(1+ρ) and −(1+ρ−η) < 0), so they are bounded by their values at u_{j−1}. d₁ is affine, so d₁⁺ is bounded by its larger endpoint value.
   - All factors are ≥ 0. Correct.
   - The code (`uniform_mid4.py`, `Gc4`/`Kc4`) matches the text.

6. **A fortiori.**
   - **Example 9.15.** η^{γ−1}(u/(1−u))^{1−γ} = (u/(η(1−u)))^{1−γ} ≥ (u/(u+η(1−u)))^{1−γ}. Here 1+ρ−2η = 1 > 0, so d₁ decreases and max{d₁(u_{j−1}), d₁(u_j)} = d₁(u_{j−1}). The old right sides therefore dominate. The (Kc) penalty is 0 (ρ > η², 1+ρ > 2η), so 4.25 > 0.70 stands.
   - **Example 9.14.** ρ = η = 0.2, and 1+ρ−2η = 0.8 > 0. The "simpler condition" implies (Gc₁) by the same two facts. The penalty is 0.
   - The remark that the simpler condition needs 1+ρ ≥ 2η (otherwise d₁(u_m) > d₁(0)) is correctly stated.

7. **Break attempt.**
   - Samples were forced into four groups: ρ < η², 1+ρ < 2η, η = 1, and generic. They put extra weight on γ ∈ (0.9, 0.995), γ < 0.05, τ < 0.03 and τ = ½.
   - The search ran over p ∈ {1.1, 1.25, 1.5, 2.5, 3, 5, 10, 2, 0.97·p_max}, a, ℓ and s.
   - 300 configurations were covered:
     - 233 with ρ < η²;
     - 226 with 1+ρ < 2η;
     - 76 with η = 1;
     - **all 300 with p ≠ 2**.
   - Grids reached 10⁻¹³ from the edges and corners, and included the curve x = au^p (both agents) and points just outside it in W (both orientations).
   - **0 violations.** The worst values were max g on S = −1.7e−3 and min X on W = +1.2e−3.
   - Separatrices were not traced for these configurations. The conclusion follows from Assumption 4.1, which is what the grids test.

**Remark 9.16.** I did not re-run the 96.9% and 92.2% figures, because `uniform_mid4.py` needs `logs/uniform_mid3_sample.npy` and is slow. Its sampler is the project's own.

### Issues (minor only)

1. *Mirror case of Q₁ ≥ q₁.* Spell out the use of the symmetry of Q₁ (see 3).
2. *Cosmetic.* The extra hypothesis "the first term in (Kc) exceeds the second" is implied by (Kc).

**No fatal or major issues in Addendum 6.**

---

## Addendum 7: dropping τη² ≤ ρ, Proposition 9.17 (`prop:Czerolimit`), and Remark 9.16's floor-free search

**Verdict:** the derivation of τη² ≤ ρ is CORRECT. Proposition 9.17 is CORRECT, with one wrong sentence in its proof (minor). The Remark 9.16 figures were checked and reproduced: the 10 sampled rescues were rebuilt independently, and the unresolved-case counts and limit-criterion figures were re-derived by re-running the project's own scripts. There are **no fatal or major issues**.

My scripts are in `<scratch>/audit_nl/`: `spot_mp.py`, `prop917.py` and `lc_copy.py`.

### (1) τη² ≤ ρ follows from the other hypotheses (Theorems 9.9 and 9.13)

g₁₁ > 0 means ρ(1+C) > (1−τ)η. The right side is > 0, because η > 0 and τ ≤ ½. So ρ(1+C) > 0, and since ρ > 0, **1 + C > 0**.

Then:
- C < 0 gives 1/(1+C) > 1, so ρ > (1−τ)η/(1+C) > (1−τ)η. The second inequality is strict because (1−τ)η > 0.
- (1−τ)η ≥ τη, since τ ≤ ½.
- τη ≥ τη², since η ≤ 1.

So in fact τη² < ρ strictly. This holds in both theorems, since C < −τ ≤ 0 in 9.9 and −τ < C < 0 in 9.13. *Minor:* the text at L278 divides by 1 + C without saying why 1 + C > 0. Add "(note 1 + C > 0, because ρ(1+C) > (1−τ)η > 0)".

### (2) Proposition 9.17

**Scaling.** Put κ = |C|, a = κ^{1/(1−γ)}α and s = κ^{1/(1−γ)}σ.
- x₁/a = σ/(ℓα) = θ is independent of κ.
- **x₁ = s/ℓ = κ^{1/(1−γ)}σ/ℓ is NOT independent of κ.** It tends to 0. The proof's sentence "x₁ = s/ℓ and x₁/a = θ do not depend on κ" is wrong about x₁. The rest of the proof correctly uses ρx₁ → 0 and q₁ → q₀, which need x₁ → 0. *Minor:* fix the sentence. Numerically, `prop917.py` confirms that x₁/a stays constant while x₁ ∝ κ^{1/(1−γ)}.

**(Gc_j).**
- Left side: κ · κ^{(γ−1)/(1−γ)} α^{γ−1} = α^{γ−1}, which is exactly the left side of (G⁰_j).
- Right side: the (G⁰_j) bracket times (1 − a u_j^p)^{γ−1}, and this factor tends to 1. Correct.

**(X\*).**
- Left side: κγρ^γ κ^{−1} σ^{γ−1} = γρ^γ σ^{γ−1}.
- Q̄(s) → 1 as s → 0: the hyperbola bound is 1 − 2(1−η)√s + O(s) → 1. For η = 1 it equals 1.
- So the right side tends to R₀. The condition γρ^γ σ^{γ−1} < R₀ is equivalent to σ > (γρ^γ/R₀)^{1/(1−γ)}. Correct.
- In fact the right side is ≥ R₀ for every s, because it decreases in Q̄ ≤ 1 and both coefficients are ≥ 0. So (X\*) holds for **all** κ, not only small κ. This is a harmless understatement.

**(Kc).**
- r₁ = θ^{1/p} is constant.
- The second term is κγρ^γ (κ^{1/(1−γ)}σ/ℓ)^{γ−1}(1 − r₁)^{γ−1} = γρ^γ(σ/ℓ)^{γ−1}(1 − θ^{1/p})^{γ−1}, independent of κ.
- The first term tends to τ(1−γ)ρθ^{(γ−2)/p}, and q₁ = η(1−x₁)(1−r₁) → q₀.
- Correct.

**Strictness.** There are finitely many strict limit inequalities: N for (Gc_j), plus (X\*) and (Kc). All the side conditions are open in κ:
- a < 1/(1+ρ);
- C > −τ;
- ρ(1+C) > (1−τ)η;
- x₁ < a, which is θ < 1.

So a single C₀ works. Correct.

**Hypothesis ρ > (1−τ)η.** This is exactly g₁₁|_{C=0} > 0. Strictness is needed so that g₁₁ > 0 holds on a left neighbourhood of C = 0. It is the right hypothesis.

**Independent check** (`prop917.py`, 60 digits).
- For (γ, ρ, η, τ) = (0.5, 0.6, 0.3, 0.3) and (0.9, 0.7, 0.5, 0.2), I found (p, α, σ, ℓ) satisfying (G⁰_j) with N = 64 and (K⁰).
- Then (Gc_j) with N = 64, (X\*), (Kc), x₁ < a and a < 1/(1+ρ) all hold at κ = 10⁻², 10⁻⁴ and 10⁻⁸.

### (3) Remark 9.16: floor-free search

**Counts.** The project's arrays give 737 failures, 85 unresolved and 652 rescued, consistent with `logs/find_mp2.log` (total coverage 99.64%).

**Ten rescued configurations, rebuilt independently** (`spot_mp.py`).
- **Method.** I used my own implementations of (X\*), (Kc) and (Gc_j), written from the manuscript text.
  - s_min: bisection on log s.
  - a: bisection on the (Kc) threshold.
  - Margins: 1e−5 rather than 1e−6.
  - p: my own grid of 96 values.
  - Verification: at 100 digits, with (Gc_j) at N = 64 including the max-of-endpoints rule for d₁.
- **Result:** all 10 rebuilt successfully. Every one satisfies (X\*), (Kc), (Gc_j) and x₁ < a at 100 digits.
  - (X\*) relative slack: 5e−7 to 8e−6.
  - (Kc) margin: about 1e−5.
  - (Gc_j) minimum relative margin: 3.4e−4 to 0.81.
  - The resulting a range from 1.6e−3 down to 1.3e−42, and 8 of the 10 have γ > 0.83.
- **Precision is not an issue.** The hits are genuine, because the conditions are monotone:
  - (X\*) in s;
  - (Kc) in a (larger a gives smaller r₁, so the first term rises, the second falls, and the penalty falls).
- **Limitation, correctly flagged in the text.** For a ~ 1e−40 no floating-point grid can test the conclusions, so for those vectors the proof is the only evidence.

**The 85 unresolved cases.** `logs/find_mp2.log` states η < 0.2 for all 85, τ < 0.07 for 81, γ > 0.77 for 7, max τ 0.116 and max η 0.189. These match the text.

### (4) Limit-criterion figures

I re-ran `code/limit_criterion.py` (seed 5, 6,000 vectors) with extra statistics (`lc_copy.py`):
- 99.45% satisfiable, with 33 failures.
- The largest τ among the failures is 0.0688, so all have τ < 0.07.
- Exactly one has η ≥ 0.2.
- None has γ > 0.79; the largest γ among the failures is 0.767.
- All of these match the text.

*Minor:*
- The log prints only 10 of the 33 failures, so the "τ < 0.07" and "all but one η < 0.2" claims cannot be checked from the log. Print the summary statistics.
- The text does not state the sampling ranges: γ ∈ (0.05, 0.98), ρ ∈ (0.02, 0.99), τ ∈ (0.005, 0.5). They differ from Remark 9.16's.
- The search fixes σ at 1.0001 times its threshold and takes the largest admissible α. That is a valid sufficient search, but not an optimal one, so 99.45% is a lower bound.

### Issues (minor only)

1. Proof of Proposition 9.17: "x₁ … does not depend on κ" is false (x₁ ∝ κ^{1/(1−γ)} → 0). Only x₁/a is constant.
2. L278: add the one-line reason why 1 + C > 0.
3. Limit-criterion log: print the failure statistics, and state the sampling ranges in the text.

**No fatal or major issues in Addendum 7.**

---

## Addendum 8: Proposition 9.17 (`prop:Kcstar`, the k = 2 lever) and the 85 residual cases

**Verdict:** Proposition 9.17 is CORRECT. The claim that all 85 residual cases are rescued was reproduced independently for 8 of the 85. The "every one of the 23,610" sentence is honestly qualified. There are **no fatal or major issues**.

My scripts are in `<scratch>/audit_nl/`: `spot_mp3.py` and `grid35.py`.

### (1) Lower bound for the k = 2 term

In (X), the k = 2 term is γ(1−2τ)Q₂^{γ−2}[(1−γ)ρ + γ(1+ρ−η)Q₂]. Since 1+ρ−η > 0, the bracket is ≥ (1−γ)ρ.

Q₂ = Q₃ + η(1−x)y ≤ Q₃ + η ≤ ρx + u + η < ρx + r(x) + η. Because γ − 2 < 0, this gives Q₂^{γ−2} ≥ (ρx + r + η)^{γ−2}, and so the term is at least γ·k₂(x).

Adding k₂ is consistent with Theorem 9.13: the earlier bound simply dropped this non-negative term.

**Mirror case** (small coordinate y, with u′ = 1 − x < r(y)). Q₂(x,y) = Q₃ + η(1−x)y ≤ Q₃ + η. Q₃ is symmetric, so Q₃ ≤ ρy + u′. The claim "Q₂ ≤ Q₃ + η holds everywhere, so the mirror case is the same" is correct. In the mirror case η(1−x)y is in fact tiny, so the bound is loose there.

### (2) Monotonicity and piece 0

- ρx + r(x) is increasing, and γ − 2 < 0, so k₃ and k₂ are decreasing.
- On (0, x⁽⁰⁾], B/k₃ is increasing: k₃/B is the A/B of Theorem 9.13, shown decreasing in Addendum 6.
- (Kc\*₀) gives B/k₃ < 1 at x⁽⁰⁾, hence on all of (0, x⁽⁰⁾].
- So k₃ − B = k₃(1 − B/k₃) is positive and decreasing. Since k₂ is also decreasing, X/γ ≥ (k₃−B)(x⁽⁰⁾) + k₂(x⁽⁰⁾) − P > 0.
- P is evaluated at q₁ and bounds the k = 1 penalty for every x ≤ x₁, because Q₁ ≥ q₁ there. This was checked in Addendum 6.

The argument is valid.

### (3) The upper bound on B for each piece

On [x⁽ⁱ⁻¹⁾, x⁽ⁱ⁾]:
- x^{γ−1} is decreasing, so it is largest at the left end.
- (1 − r(x))^{γ−1} is increasing (r rises, the exponent is negative), so it is largest at the right end.
- k₃ + k₂ is smallest at the right end.

So (Kc\*_i) gives X > 0 on each piece. With M = 0 and k₂ dropped, the condition reduces to (Kc). Correct.

The code (`find_mp3.py`, `Kc_star`) matches the text. Its 41 points run from 10⁻⁸x₁ to x₁, and its endpoint choices are the ones above.

### (4) The 85 residual cases

**Log.** `logs/find_mp3.log` reports "rescued 85 of 85".

**Independent rebuild of 8 cases** (`spot_mp3.py`).
- **Method.** My own implementations of (X\*), (Gc_j) with N = 64, and (Kc\*):
  - M = 40 points, log-spaced from 10⁻⁹x₁ (not the project's 10⁻⁸);
  - s at s_min(1 + 10⁻⁵);
  - a at a_Gc,max(1 − 10⁻⁵), using that (Gc) gets harder as a grows;
  - my own grid of p.
- **Result: all 8 found**, and verified at 100 digits:
  - (X\*) relative slack: 1.1e−6 to 5.9e−6;
  - (Gc) relative slack: 1.1e−6 to 5.8e−6, set by the margin;
  - (Kc\*) minimum over pieces: 3.5 to 13.1, comfortable;
  - the old (Kc) is negative (−0.23 to −1.25) in every case, as expected for vectors it could not cover.
  - p ranged from 1.03 to 1.15, and a from 7.4e−3 down to 8.6e−20.
- **Grids.** For the five of these with a ≥ 10⁻⁶, independent grids (`grid35.py`) reached 10⁻¹³ from the edges and corners, and included the curve x = au^p for both agents and the W-side neighbourhood of that curve (both orientations). They gave max g on S between −0.011 and −0.026, and min X on W between +0.60 and +1.11. **No violations.**

**`logs/validate_35.log`.** It reports 64 grid-checked cases with 0 violations, and 4 separatrices approaching the corner (x ≈ 6e−4 to 1e−3 at δ = 10⁻⁴). This matches the text. *Minor:* `validate_35.py` reads a from the log rounded to 3 significant figures. a sits just below the (Gc) threshold, so the rounded value can fall on the wrong side, and the grid then checks a set slightly different from the certified one. My grids above use the exact a.

**Rigour.** "Re-verified at 80 digits" is high-precision floating point, not interval arithmetic. With relative margins of about 1e−6, against 80-digit evaluation, the risk is negligible. But these per-vector claims are numerical, not certificates. The text calls them sample statements, which is fine.

**Precision of the earlier coverage.** The bulk of the coverage, 96.9% of the 23,610 vectors, came from a double-precision search with no margins (`uniform_mid4.py`). Borderline hits there were not re-verified. *Minor:* either say so, or re-verify those hits with margins as for the last 737.

### (5) "Every one of the 23,610 sampled vectors"

The sentence is immediately followed by "This is a statement about a random sample, not a proof for all parameters." That is honest. **Suggested wording:** "for every vector of this sample (double-precision search for 96.9%, 40/80-digit search with margins for the rest)".

### The diagnosis claim (`logs/diag_35.log`)

The text says the X ≤ 0 layer "stays at least 66 times closer to the edge than the wedge where g ≥ 0 begins".
- The log prints the ratio for only 12 of the 85 configurations; their minimum is 66.7. It then gives the summary "ratio ≤ 1 in 0 of 85".
- So "at least 66×" is supported only for the 12 printed cases. For all 85 the log supports only "ratio > 1".
- The script that produced this log is not in `code/`. `diag_mid5.py` does something different, and no file contains "x_g/x_X".
- So the claim is not reproducible from the project.

It is used only as motivation, not in any proof. *Minor:* include the script, and print the minimum over all 85, or weaken the sentence to "the X ≤ 0 layer never reaches the g ≥ 0 wedge (grid check)".

### Issues (minor only)

1. `diag_35.log` provenance and the "66×" figure: see above.
2. `validate_35.py` uses a rounded to 3 significant figures.
3. The double-precision, margin-free search behind 96.9% of the "every sampled vector" statement.

**No fatal or major issues in Addendum 8.**

---

## Addendum 9: Theorem 10.7 (`thm:halfdelay`, κ*/2 on the strong stable manifold)

**Verdict: CORRECT WITH GAPS.** The gaps are minor. The skeleton is sound, and each gap is closed by a precise citation or a few lines of argument; these are given below. The numbers match the log, and they match my own earlier run (Addendum 1, M1: 59.41, 58.25, 57.87 at ε = 1e−5, 1e−6, 1e−7). There are **no fatal or major issues**.

### The start (z̄, z̄)

- The diagonal is invariant.
- ṁ lies between SA_r^∓(ε + b_r^∓(m − z̄)²) on [z̄, z̄ + r].
- So the time to z̄ + r is arctan(r√(b/ε))/(SA√(bε)), which times √ε tends to (π/2)/(SA√b).
- The time from z̄ + r to m₁ is O(1), so it contributes nothing after multiplying by √ε.
- Letting r → 0 gives κ\*/2.

Correct, and self-contained.

### (i) Rate conditions near the ghost

The normal rate along Σ is S z²(1−z)²(a−β) ≤ −k (Lemma 10.6). The tangential rate is ∂_m ṁ. On the diagonal this is ∂_m[S m(1−m)²Γ(m)(ε + C\* − R_τ(m))], which is O(ε + |m − z̄|) and can have either sign.

Fenichel's conditions for an attracting manifold compare only the normal contraction with the tangential rates. The sign of the tangential rate is irrelevant:
- the Lyapunov-type number for the normal direction must be < 1;
- the ratio of the normal rate to the tangential rate must be < 1/r for C^r fibres.

With |tangential| < k/4 and normal ≤ −k, both conditions hold for any finite r, once r₁ and ε₁ are small. So a slow, sign-changing tangential flow at the ghost is **not** an obstruction. **Uniformity in ε is fine.**

### (ii) Manifold with boundary and validity of the fibres

Σ is a segment of the globally invariant diagonal. At ε = 0 the flow on Σ points up on both sides of z̄, so Σ is inflowing at its lower end and overflowing at its upper end. Neither Fenichel 1974 nor 1977 applies verbatim. The standard fix is the one the text gestures at; it should be stated:
1. Multiply the **tangential component only** by a cutoff that vanishes outside |z − z̄| ≤ 2r₁. This makes the segment's endpoints equilibria, so the segment is compact and invariant.
2. Keep the cutoff so that the tangential rates stay below k/4.
3. The modified system has a C^r stable foliation.

The fibres of the true system coincide with those of the modified one for orbit pieces that stay in the unmodified region {|z − z̄| < r₁, s small}. The proof uses fibres only on such pieces: from t₀ until the base orbit reaches z̄ + r < z̄ + r₁. It is valid. *Minor:* state the cutoff explicitly. A reference with the boundary treatment is Jones, *Geometric singular perturbation theory* (LNM 1609, 1995), §3–4, or Wiggins, *Normally Hyperbolic Invariant Manifolds in Dynamical Systems* (1994).

### (iii) Regularity of the base map in (q, ε), and what is really needed

The proof needs β_ε = o(√ε), not O(ε).
- **C⁰ is not enough.** It gives only β_ε → 0, and arctan(β_ε √(b/ε)) need not tend to 0.
- **Hölder continuity in (q, ε) with exponent > ½ is enough.**
- **C¹ holds** if ε is adjoined as a state variable (ε̇ = 0). Then Σ × [0, ε₁] is a normally attracting invariant manifold of the suspended field; the ε direction is tangential with rate 0. Under power weighting the field is real-analytic in the open square and affine in ε, so Fenichel's C^r foliation theorem gives a base map that is C^{r−1} in (q, ε) for any r. In particular it is C¹.

*Minor:* say "by adjoining ε̇ = 0" explicitly. Without that, Fenichel's theorem gives smoothness in q for each fixed ε, but not uniformity or smoothness in ε.

### (iv) "Points converging faster than every tangential rate lie on the fibre"

As worded, this is imprecise: near z̄ the tangential rates are ≈ 0. The correct and sufficient argument uses the shape of the ε = 0 flow on the diagonal.

Let q = Φ⁰_{t₀}(p) lie on the fibre of some base point b near z̄. Then |Φ_t q − Φ_t b| ≤ K e^{−kt/2} while both stay near Σ. Also Φ_t q → (z̄, z̄) at an exponential rate, by ṡ ≤ −ks and δ ≤ s/θ₀. Consider the three positions of b:
- **b < z̄.** The base orbit approaches z̄ only algebraically, like 1/(Abt). Then |Φ_t q − z̄| ≳ 1/t, a contradiction.
- **b > z̄.** The base orbit reaches z̄ + r in finite time, while q stays exponentially close to z̄. This contradicts the tracking estimate before the exit time.
- So **b = (z̄, z̄).**

*Minor:* replace the sentence with this argument.

### (v) Comparison of exit times

The tracking distance at time τ_ε is K e^{−kτ_ε/2}|q − b| → 0. At the level m = z̄ + r, both ṁ values are ≥ SA_r^− b_r^− r² > 0 (the true orbit's by the m-equation, since its s is tiny). So the crossing times differ by O(e^{−kτ_ε/2}) = o(1).

After the crossing, the remaining time to {min ≥ m₁} is bounded uniformly in ε by the outside-N_r bound of Theorem 10.3.

So T_ε(p) = t₀ + τ_ε + O(1), and √ε τ_ε → (π/2)/(SA_r√b_r) + o_r(1). Correct.

### Numbers (`logs/half_delay.log`)

| ε | Strong-stable start | Diagonal start |
|---|---|---|
| 1e−4 | 62.922 | 62.923 |
| 1e−5 | 59.408 | 59.409 |
| 1e−6 | 58.253 | 58.255 |
| 1e−7 | 57.878 | 57.884 |
| 1e−8 | 57.761 | 57.780 |

- κ\*/2 = 57.692.
- These match the text, including "agree within 0.02": the largest difference is 0.019, at 1e−8.
- They are consistent with my independent runs in Addendum 1 (M1), from the same start, which I located by bisection: 59.41, 58.25, 57.87.

### Minimal statement that closes the proof

Cite this:

> **Lemma.** Let F_ε be C^r (r ≥ 2) in (q, ε), and let Σ be a compact segment, invariant for all ε ∈ [0, ε₁], that is normally attracting with rate ≤ −k and has tangential rates < k/4 in absolute value. After a tangential cutoff outside Σ, there is a C^{r−1} map π(q, ε) on a neighbourhood U of Σ, with π(·, ε) the base point of the stable fibre through q. Moreover |Φ^ε_t q − Φ^ε_t π(q, ε)| ≤ K e^{−kt/2} for as long as both orbits remain in U.

This is Fenichel's stable-foliation theorem applied to the suspended system. Add the three-case argument of (iv). Hölder continuity with exponent > ½ in ε would suffice in place of C¹.

### Issues (all minor)

1. State the tangential cutoff and the suspension by ε̇ = 0 explicitly. The latter is needed for regularity in ε.
2. Replace "faster than every tangential rate" with the three-case argument of (iv).
3. Remark that o(√ε) is all that is used: C⁰ dependence would not suffice, Hölder > ½ would.

**No fatal or major issues in Addendum 9.**

---

## Addendum 10: Theorem 9.19 (`thm:negCstripcusp`) and Remark 9.20

**Verdict:** Theorem 9.19 is CORRECT. There are **no fatal or major issues**. The script is `<scratch>/audit_nl/sc_break.py`, an implementation independent of `code/strip_cusp.py`.

### (1) The g bounds on a u-piece [u_{j−1}, u_j], for x ≤ q₀ + au^p ≤ x̂

**Bound one.** The k = 3 term plus the risky term is at most (C+τ)ρ^γ x^{γ−1} y^γ (per γ). This uses Q₃ ≥ ρxy and ∂_x Q₃ ≤ ρy, and holds for every x.
- C + τ < 0, x ≤ x̂ and y = 1 − u ≥ 1 − u_j.
- So the bound is ≤ −|C+τ|ρ^γ x̂^{γ−1}(1−u_j)^γ.

**Bound two.** The risky term is ≤ −|C|ρ^γ x̂^{γ−1}(1−u_j)^γ.
- The k = 3 term is at most τd₃(u)⁺Q₃^{γ−1}.
- Q₃ ≥ (1−x)u ≥ (1−x̂)u_{j−1}, which needs u_{j−1} > 0 (stated).
- d₃⁺(u) ≤ d₃⁺(u_{j−1}), since d₃ decreases.

**The k = 1, 2 terms.** They are at most (τd₁⁺ + (1−2τ)d₂⁺)Q₂^{γ−1}.
- Q₂ ≥ Q₃ + η(1−x)y ≥ (1−x)(u + η(1−u)) = (1−x)(η + (1−η)u).
- 1 − x ≥ 1 − x̂, and η + (1−η)u ≥ η + (1−η)u_{j−1}, because 1 − η ≥ 0.
- The exponent γ − 1 is negative, so these are the right directions.
- The endpoint rules for the d_k are as in Theorem 9.13: d₁⁺ at whichever endpoint is larger, d₂⁺ at u_{j−1}.

All three substitutions are correct, and `A_ok` matches the text. For u > u_m, case 1 of the proof of Theorem 9.4(a) applies.

**Consistency check (not stated in the text).** Condition (a) forces h ≤ 0 on (0, q₀), so it cannot hold with q₀ > q\*. The theorem is therefore never vacuous for that reason.

### (2) Points of W with xy < s

Such a point is not in the square, so max > ℓ and min < s/ℓ. Say the minimum is x. The point is not in S, so x > q₀ + au^p ≥ q₀ and u < ((x − q₀)/a)^{1/p} = r(x).

If s/ℓ ≤ q₀, no such point exists, which is why the x-partition is needed only when s/ℓ > q₀. The mirror case uses σS in the same way. Correct.

### (3) The shifted cusp on [x_{i−1}, x_i]

- Q₃ ≤ ρx + u ≤ ρx_i + r(x_i), since r is increasing. So k₃ ≥ its value at x_i.
- Q₂ ≤ Q₃ + η, so k₂ ≥ its value at x_i (as in Proposition 9.17).
- xy ≥ x(1−u) ≥ x_{i−1}(1 − r(x_i)). This needs r(x_i) < 1, which follows from r(s/ℓ) < 1 and monotonicity.
- Q₁ ≥ Q₂ ≥ η(1−x)(1−u) ≥ q₁, so P bounds the k = 1 penalty.
- Mirror case: by the symmetry of Q₁ and Q₃, and Q₂ ≤ Q₃ + η everywhere (Addendum 8).

The claim that **no ratio argument is needed** is correct. The x-partition starts at x₀ = q₀ > 0, so x_{i−1}^{γ−1} ≤ q₀^{γ−1} < ∞, and the finitely many pieces cover [q₀, s/ℓ]. In Theorem 9.13 the ratio argument was needed only because the cusp reaches x = 0.

`KS_ok` uses a first piece [q₀, q₀ + 10⁻¹⁰(x₁ − q₀)] with x_l = q₀, which is consistent with this.

### (4) Retreat of agent 2

On S, agent 2's partner has probability x ≤ q₀ + a(1−y)^p ≤ q₀ + a, because u ≤ 1. Case 1 needs this partner probability to be < 1/(1+ρ). So **q₀ + a < 1/(1+ρ) is exactly what is needed**: without a cap on S, x ranges up to q₀ + a.

Forward invariance: x falls and u rises, so x ≤ q₀ + au^p is preserved.

The limit is (0, 0), using g(·, 0) < 0. This needs η < 1, which holds: C < −τ and g₁₁ > 0 give ρ > η.

### (5) Conclusion via Theorem 9.4(c)

The hypotheses of Theorem 9.4 hold: C < −τ and g₁₁ > 0. Theorem 9.4(a) gives finitely many zeros of D and 1 ∈ Z. Assumption 4.1 is established above, and (X\*) is valid because τη² ≤ ρ (Addendum 7). So Theorem 9.4(c) gives e_i = q\*. Correct.

### (6) Break attempt

- **Sample.** Admissible vectors with C < −τ, deliberately concentrated near −τ: C − (−τ) uniform on 1, 10% or 1% of the interval. τ was oversampled near 0 and at ½. Of 513 tried, **200 were covered by my own strip-and-cusp search but fail Theorem 9.9** at every s on a 500-point grid.
- **Grids.** The x-grid reached 10⁻¹⁴ and included 200 points scaled to q₀. The y-grid reached 10⁻¹⁴ from the top edge. I also checked the curve x = q₀ + au^p, and points of W just outside it, in both orientations.
- **Result: 0 violations.** The worst values were max g on S = −5.1e−4 and min X on W = +0.035.
- **Thin sets.** In 3 configurations q₀ < 10⁻¹³, close to the grid's resolution. This is consistent with the remark's "S too thin for the grid in 2 of 150".

**`logs/strip_cusp_validate.log`** reports 150 configurations and 0 violations.
- Separatrices at y = 1 − 10⁻⁵ match q\* to 0.04%, 0.6% and 1.5% when q\* ≫ 10⁻⁵ (q\* = 0.0505, 1.28e−3 and 5.90e−3).
- The two cases with q\* ≪ 10⁻⁵ are rightly excluded from the "1.5%" claim.

The 94.4%, 55.8%, 81% and 17% coverage figures were **not re-run**. As the remark says, they come from a double-precision search with no margins.

### Issues (minor only)

1. Add the one-line consistency remark that (a) implies q₀ ≤ q\*. This explains why the search uses q₀ = f·q\* with f < 1.
2. As in earlier addenda, the coverage search is double precision without margins. The remark states this, which is adequate for a sample statement.

**No fatal or major issues in Addendum 10.**

---

## Addendum 11: Lemma 9.21 (`lem:Cfree`), Theorem 9.22 (`thm:cover`), Remark 9.23

**Verdict.**
- **Lemma 9.21:** CORRECT.
- **`check_box`:** encodes the lemma faithfully, with one non-enclosed rounding.
- **Theorem 9.22:** CORRECT WITH GAPS. **One major issue (rigour)**: the interval arithmetic is not a proof-grade enclosure. Independent re-verification of 20 boxes supports the result.
- **The 74% volume claim:** reproduced.

Scripts are in `<scratch>/audit_nl/`: `cover_reverify.py`, `cover_vol.py` and `iv_explog_test2.py`.

### (1) The scaled substitutions in the lemma

Put K = |C|^{1/(1−γ)}.
- **|C|K^{γ−1} = |C|·|C|^{−1} = 1.** Correct.
- **K ≤ K_max = τ^{1/(1−γ)}**, because |C| < τ.
- **(X\*).** The left side is |C|γρ^γK^{γ−1}σ^{γ−1} = γρ^γσ^{γ−1}. The right side is ≥ R₀, because Q̄ ≤ 1 and the coefficients are ≥ 0 (τη² < ρ, Addendum 7).
- **(Gc_j).** The left side is α^{γ−1}·(C-free factors). (1 − au^p)^{γ−1} increases in a, and a = Kα ≤ αK_max, so replacing a by αK_max is conservative. This needs αK_max u^p < 1, which is checked (`fac`).
- **(Kc\*).** r(x^{(i)}) = (θ·10^{e_i})^{1/p} = r_i is C-free.
  - B(x^{(i)}) = γρ^γ(σ/ℓ)^{γ−1}10^{e_i(γ−1)}(1−r_i)^{γ−1}.
  - Replacing ρx^{(i)} by ρx_{1,max}10^{e_i} lowers k₃ and k₂, because γ − 2 < 0. Conservative.
  - Replacing q₁ by η(1−x_{1,max})(1−θ^{1/p}) lowers q₁ and raises P. Conservative.
  - x_{1,max} = θαK_max < 1, so q₁ > 0.
- **Piece 0.** The conservative k₃(x⁽⁰⁾) > B(x⁽⁰⁾) implies the true inequality. The ratio argument (p < p_max) then applies to the true k₃ − B.
- **Side conditions.** a ≤ αK_max < 1/(1+ρ); x₁ < a because θ < 1; ℓ < 1/(1+ρ); 1 < p < p_max(γ).

All correct. *Minor:* the lemma's text gives only B(x^{(i)}). It should also give the scaled B_up for i ≥ 1, γρ^γ(σ/ℓ)^{γ−1}10^{e_{i−1}(γ−1)}(1−r_i)^{γ−1}, which the code uses correctly.

### (2) Does `check_box` encode the lemma?

Yes, item by item:
- **p.** Checked against p_max at γ_lo. This is right because p_max = (2−γ)/(1−γ) increases in γ (derivative 1/(1−γ)²).
- **ℓ, "alpha size" and "theta".** αK_max(1+ρ) < 1 is equivalent to αK_max < 1/(1+ρ). θ < 1 is checked on the upper end.
- **R₀ and (X\*).** As in the lemma.
- **(G_j).** Same L, fac and Rb as Theorem 9.13. The partition is u_j = u_m(ρ)·j/N, which is exact since N = 16. d₁ uses `imax` of the two endpoint intervals, then `pos`, which is a correct enclosure of max{d₁(u_{j−1}), d₁(u_j)}⁺.
- **(K\*).**
  - B_up uses `prev` = 10^{e_{i−1}} and r_i. Correct.
  - Piece 0 checks k₃ > B₀ and k₃ − B₀ + k₂ > P. Correct.
  - The last point e_M = 0 gives te ∋ 1, so x^{(M)} = x₁.
- **`tep = 10^{fl(e/p)}`: one non-enclosed rounding.** The exponent e/p is formed in floating point, not as an interval. So r_i encloses θ^{1/p}10^{fl(e_i/p)}, not θ^{1/p}10^{e_i/p}. The relative error is up to ln10·½ulp(8) ≈ 2e−15, about 9 ulps, which exceeds the 4-ulp pad. The margins make this numerically irrelevant, but it is a hole in the enclosure. **Fix:** `tep = te.pw(one/I(p))`, or `I(10.0).pw(I(e)/I(p))`.
- **Interval exponents.** `pw` takes the extremes of b^x over the four corners. For b > 0 this is valid, because b^x is monotone in b for fixed x and monotone in x for fixed b.

### (3) Soundness of the hand-rolled interval arithmetic

**Add, subtract, multiply, divide.** IEEE-754 guarantees a correctly rounded result (error ≤ ½ ulp). One `nextafter` outward is therefore a valid enclosure, and two is safe. Under- and overflow are fail-safe (subnormal padding still covers the absolute error, and inf fails the comparisons). Division asserts that 0 is not in the divisor. `pos()` and `imax` are correct.

**Powers: not proof-grade.** Python's `**` calls the platform's libm `pow`. IEEE-754 does **not** require `pow` to be correctly rounded, and the program assumes an error below 4 ulps without a cited bound. Typical libms are within 1 ulp, so this is very likely true, but it is not proved.

**The enclosure test (`check_cover_mid.py`)** covers only bases in (1e−6, 3) and point exponents in (−3, 3). The certificate uses base 10, exponents up to about 10 (1/(1−γ) for γ ≤ 0.9) and interval exponents.

**mpmath's `iv` cannot simply replace libm.** Besides the fractional-power failures found earlier, I found that **`iv.exp` also misses the true value**, by about 1 ulp at 80 bits, in 1 of 5,000 random tests (`iv_explog_test2.py`, e = −1.66983…).

**What would make it rigorous.** Re-run `check_box` on all 18,743 boxes with a library that guarantees directed rounding for exp, log and pow, for example Arb (python-flint `arb`) or MPFR (gmpy2 with RoundUp/RoundDown contexts). At the same time, form e/p as an interval. Alternatively, keep libm and cite a proved error bound for the specific libm, but that is weaker.

**Severity: major for the theorem's status as a proof, not for its truth.** Remark 9.23 already says the arithmetic is "tested but not formally verified" and asks for an Arb check. Until that is done, the label "computer-assisted" overstates. **Fix:** either run the Arb check, or call Theorem 9.22 "verified numerically with outward-padded floating point" until it is run.

### (4) Skipping inadmissible boxes

A box is skipped if ρ_hi ≤ (1−τ_hi)η_lo, which is the supremum of ρ − (1−τ)η over the box being ≤ 0. Correct.

Skipping affects only the volume statement. Theorem 9.22 is about 𝒰, the union of certified boxes, so soundness is unaffected.

Certified boxes may contain inadmissible points. Those are checked conservatively, and the theorem quantifies only over admissible C.

### (5) Independent re-verification of 20 certified boxes (`cover_reverify.py`)

**Method.** I coded the conditions from the lemma's text (not from `cover_mid.py`) in mpmath `iv` at 200 bits, with three safeguards:
- all transcendental results widened by a relative 2⁻¹⁵⁰;
- every power computed as exp(e·log b);
- e_i = −8 + 8i/M and e_i/p formed exactly as intervals.

**Result.** **All 20 random certified boxes pass.** They span γ from 0.275 to 0.9 and τ from 0.1 to 0.475, using the (p, α, σ, ℓ) stored in the JSON.

**Controls.** α × 10³, σ × 10⁻³ and p = 1 all fail, as they should.

This check is independent and far more precise than the original, but it is not proof-grade either: it relies on mpmath's exp and log at 200 bits being accurate to better than 2⁻¹⁵⁰.

### (6) The volume claim

I integrated the admissible volume of each box exactly in ρ, with a 24×24 midpoint rule in (η, τ):
- admissible volume of 𝒟: 0.14053;
- certified: **74.42%**;
- failed: 25.58%;
- total 1.000001.

This confirms "74%", and it confirms that the certified and failed leaves tile the admissible part of 𝒟 with no gaps. The JSON metadata match the text: domain [0.1, 0.9]³ × [0.1, 0.5], root grid 8×8×8×4 = 2,048, maximum depth 6, 18,743 certified boxes and 24,674 failed.

### Issues

1. **Major (rigour of Theorem 9.22).** The pow/exp primitives rely on unproved libm accuracy. Re-run with Arb or MPFR, or soften "computer-assisted proof" to "numerically verified" until then. See (3).
2. *Minor.* The exponent e/p is not formed as an interval. See (2).
3. *Minor.* The enclosure test does not cover the bases, exponent ranges and interval exponents actually used.
4. *Minor.* Spell out the scaled B_up in the lemma.

**One major issue, (1). No fatal issues.**
