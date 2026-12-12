# Audit of fable/A_sharing/REPORT.md (Lemma F, Theorem A, Corollary B, Finding C)

## Overall verdict: CORRECT WITH FIXES

No step fails. Every fix needed is a missing sentence or a sub-case that is not spelled out; none changes a statement. The result is conditional in the same way the paper is: it depends on the computer-assisted Theorems 6.1 and 6.2 and on Theorem S15 (behind Corollary 6.3). It is "unconditional" only in the sense that it drops τη² ≤ ρ. Caveat: I audited the REPORT summary, not a full write-up, and the summary is lossy in places (Findings 2 and 3).

## Findings

**1. (minor) Corollary B, case "ε₂ = + with γ < γ₀", stated at level τ.**
- The report says: "Cor 6.3(c) gives N=2, so D_τ′ > 0 and the basin is the whole square."
- What Cor 6.3(c) actually gives is: "N = 2, and ζ₁ is a touch point with D > 0 on both sides." It does not say that ζ₂ = 1. Having ε_N = + does not imply 1 ∈ Z: ζ₂ could be an interior sink with D < 0 on (ζ₂, 1).
- Missing sentence: "If A_τ ≠ ∅, then D_τ > 0 near 1, so ζ₂ = 1, D_τ ≥ 0 on (0,1), D_τ′ > 0 on (0,1), and A_τ′ = (0,1)² by Prop 3.4(a). If ζ₂ < 1, then A_τ = ∅ and the inclusion is trivial."
- Where "A_τ ≠ ∅ ⇒ D_τ > 0 near 1" comes from matters. Do **not** take it from the proof of Thm 7.2(b). That proof uses the sentence "The flow under τ preserves order", which needs cooperativity (Lemma 5.2, τη² ≤ ρ). Use the Lemma 3.1 argument of Lemma 4.4, step 4: if D < 0 on (z₀,1) and p → (1,1), the more willing agent eventually has M g(M,m) < D(√(mM)) < 0, so M cannot tend to 1. That argument uses no cooperativity.
- The same sentence is needed wherever Corollary B uses "A_τ ≠ ∅ ⇒ 1 ∈ Z_τ, ε_N = +".

**2. (minor; presentation, but a real logical obligation) The case analysis must be run at both levels, τ and τ′.**
- Two facts are needed at τ: A_τ is an open, invariant upper set, which needs the conclusions of Thm 4.2 there; and A_τ ≠ ∅ ⇒ 1 ∈ Z_τ.
- At τ′ the τ′-trajectories must converge. The hypothesis "every τ′-trajectory converges to a point of Z_τ′" in Theorem A is **not** provided by any paper result when ε₂′ = + and γ < γ₀. Cor 6.3(c) gives only N′ = 2 and a touch point; its basin statement is conditional on "If Assumption 4.1 holds". So Corollary B cannot cite Theorem A in that sub-case. It needs its own ω-limit argument, which the report sketches.
- My complete case split at τ′, given A_τ ≠ ∅, so that D_τ′ > D_τ > 0 near 1, 1 ∈ Z_τ′ and ε_N′ = +:
  - N′ = 1: D_τ′ > 0 on (0,1), so Prop 3.4(a) applies.
  - ε₂′ = −: Thm 6.1 with Thm 5.5(a) gives Thm 4.2(i).
  - ε₂′ = + and γ ≥ γ₀: Thm 6.2.
  - ε₂′ = + and γ < γ₀ (so γ ≤ γ₁): Cor 6.3(c) gives Z_τ′ = {s, 1}, with s a touch point and D_τ′ ≥ 0. Use the ω-limit argument.
- This covers every case. The summary mixes the τ-level and τ′-level cases and should list them separately.

**3. (minor) The ω-limit argument in the touch case is valid but needs three details written out.** I checked it.
- (a) **m(t) is non-decreasing.** By Lemma 3.1, for x < y ≤ 1 we have x g(x,y) > D(√(xy)) ≥ 0. On the diagonal, D_τ′ ≥ 0. So m(t) ↑ m* ∈ (0,1].
- (b) **(s,s) is excluded.** D_τ(s) < D_τ′(s) = 0, so s lies below the top zero c of D_τ. The diagonal points of the closure Ā_τ are exactly [c,1). By Lemma F the trajectory stays in A_τ, so its ω-limit set lies in the closure of A_τ, which does not contain (s,s).
- (c) **(m*,1) is excluded.** Do not argue through "invariance of the ω-limit set on the edge". The field is not shown to extend to the closed square as a flow. Use a quantitative argument instead:
  - g is continuous on (0,1)×(0,1].
  - m* g(m*,1) > D(√m*) ≥ 0. Lemma 3.1 explicitly allows y ∈ (0,1], and Lemma 4.4, step 3, uses it the same way, so the strict inequality at y = 1 is legitimate.
  - ṗ = p²(1−p)²g is bounded near (m*,1).
  - So each visit to a small ball around (m*,1) raises m by a fixed δ > 0. This contradicts m(t) ↑ m* when m* < 1.
- Interior off-diagonal ω-points are excluded because m increases strictly there. Interior diagonal points (z,z) with z ≠ s are excluded because D_τ′(z) > 0. So the ω-limit set is {(1,1)}.

**4. (minor) "γ₀ < γ₁ is established".** Yes, trivially. Both are defined as explicit doubles: "the double-precision number nearest to 0.12" (§6.2) and "nearest to 0.47" (§6.3). So γ < γ₀ ⇒ γ ≤ γ₁, and Cor 6.3 applies. Cor 6.3(c)'s conclusion "N = 2, touch point" is proved without Assumption 4.1: (a)'s first sentences and the proof of (c) use only Theorem S15. Thm 6.2 covers γ₀ ≤ γ < 1. Together they cover all of γ ∈ (0,1).

**5. (minor, wording) "Unconditional for (1,1)".** The result rests on:
- Thm 6.1: computer-assisted for every γ < 1/2, and for ρ < τη² when 1/2 ≤ γ ≤ γ̄, per Table 2;
- Thm 6.2 (computer-assisted);
- Theorem S15 (computer-assisted).

It also needs the standing scope 0 < γ < 1, C > 0, 0 < ρ < 1, and **0 < η** ≤ 1, because Thm 7.1 needs η > 0 (E(0) = η). The paper's model allows η = 0, so η = 0 is excluded and should be stated. The report's "Risk" line says this correctly; the word "Unconditional" in the Corollary B line should say "without τη² ≤ ρ".

**6. (minor) Theorem A: "The paper's two degenerate touch-point exceptions are kept"** is undefined. Neither the summary nor the paper's §7 says which exceptions these are. State them or delete the sentence. The proof as summarised needs no exception. Strictness uses only D_τ′(ζ) > D_τ(ζ) = 0 when ζ ∈ (0,1).

## Checks that passed (with the paper text they rely on)

- **(★) c ≫ 0 at every point.**
  - Under (7.1), "∂g/∂τ = ∂Φ/∂x", g is affine in τ, so F^τ′ − F^τ = (τ′−τ)·S p_i(1−p_i)∂_xΦ(p_i,p_j) exactly. The factor c does not depend on τ.
  - Thm 7.1 states "∂_xΦ(x,y) > 0 for all (x,y) ∈ (0,1)²" for 0 < γ ≤ 1, 0 < η ≤ 1 and 0 < ρ < 1, with no condition on τη², C or τ.
  - So c ≫ 0 holds strictly at every point of the open square, for every 0 ≤ τ < τ′ ≤ 1/2.
  - D_τ′ − D_τ = (τ′−τ) z ∂_xΦ(z,z) > 0 on (0,1).
- **Lemma F.**
  - (u1) and (u2) are correct for any upper set.
  - The small-time step is pointwise. For q ∈ Ū we have φ^τ_t q ∈ Ū, because U is φ^τ-invariant in both time directions and φ^τ_t is a homeomorphism (Lemma A.1, flows "for all t ∈ ℝ"). Then φ^τ′_t q ≫ φ^τ_t q puts it in int U.
  - First-exit step: at q*, expand both backward flows. φ^τ_{−s}q* − φ^τ′_{−s}q* = s(F^τ′ − F^τ)(q*) + o(s) ≫ 0, and φ^τ′_{−s}q* = q′(t*−s) ∈ int U while φ^τ_{−s}q* ∈ ∂U. This contradicts (u2).
  - The backward τ-flow is legitimate by Lemma A.1. No sign of X is used anywhere.
- **Theorem A.**
  - U = {Lim_τ ≥ ζ_i} is the region y > H_i(x) or y ≥ H_i(x), by Thm 4.2(iii)–(iv), with H_i non-increasing. So U is an upper set, and it is invariant.
  - If ζ′ < ζ, every diagonal z ∈ (ζ′,ζ) has (z,z) ∈ U. Since the diagonal dynamics are one-dimensional, D_τ > 0 on (ζ′,ζ), and then D_τ′ > 0 on [ζ′,ζ) when ζ′ > 0.
  - The case ζ′ = 0 is excluded because 0 ∈ Z needs D < 0 near 0.
  - Strictness is correct.
- **Corollary B, strictness.** Boundary points q of the open set A_τ satisfy φ^τ′_t q ∈ int A_τ = A_τ ⊆ A_τ′ (Lemma F(1)), so q ∈ A_τ′. Boundary points exist because the square is connected.

## What I verified independently

All scripts are in <scratch>/audit/A/. The field g = ∂_x J was re-derived symbolically (sympy) from (2.1)–(2.3). I did not use model.py or common.py for the field.

1. **Finding C reproduced** (indep_order.py).
   - Method: my own fixed-step RK4 at h = 0.05, 0.025 and 0.0125. All three agree to all 11 printed digits.
   - Logits at t = 357: agent 2 is −0.29629315471 at τ and −0.29921058367 at τ′, a difference of **−2.9174289531e−3**. Agent 1's difference is +0.448. This matches the report exactly.
   - DOP853 on a dense grid: agent 2's difference is negative only for t ∈ [339.1, 379.1]. Its minimum is −2.917e−3, at t ≈ 357. Agent 1's difference never goes negative.
   - Limits: 0.43744 at τ and 0.44878 at τ′, so the limits are ordered.
   - τη² − ρ = 0.360 > 0, so this does **not** contradict Thm 7.2 (a), whose hypothesis concerns the lower level.
   - Size: about 7×10⁻⁴ in probability, roughly eight orders of magnitude above integrator disagreement. The sign is robust.
2. **c > 0** (indep_c.py). 4×10⁵ random points: logits in [−12,12], γ ∈ [10⁻³,1], ρ ∈ (0,1), η ∈ [10⁻⁴,1]. The smallest value of g(τ=1/2) − g(τ=0) was +9.6e−8, with no non-positive value.
3. **Basin inclusion with τη² > ρ and X < 0 somewhere at τ** (indep_basin*.py). The boundary height H was found by bisection in y. Classification is rigorous on the A side (stop once m exceeds the top zero of D plus 0.01, then apply Prop 3.4(a)).
   - Three parameter sets had a saddle, (1,1) attracting and X < 0 on a grid at τ.
   - Comparisons: 6 + 4 + 4 x-values. In every one H_τ′ ≤ H_τ, with 0 violations. One set loses its saddle at τ′, and A_τ′ becomes the whole square.
   - This check is weak. X < 0 was marginal (min X/γ between −0.011 and −0.000), and such sets were rare in random search (3 in 24,000 draws). Finding C's set has min X/γ ≈ −424 but no basin of (1,1). I did not find a strongly non-cooperative set with a non-trivial basin of (1,1).

I did not re-check the paper's computer-assisted theorems, the report's order_search counts ("1 failure in 7440"), or the novelty claim.
