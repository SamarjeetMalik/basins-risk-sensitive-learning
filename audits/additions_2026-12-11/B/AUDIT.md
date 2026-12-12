# Audit B: the C = 0 claims (fable/B_Czero/REPORT.md)

Sources read: paper87.txt (§2 eq. (2.6), §4 Assumption 4.1 / Theorem 4.2 / Prop. 4.10, §5 Lemma 5.1, 5.2, 5.4, Theorem 5.5,
§9 Prop. 9.3, Theorem 9.4, Cor. 9.6, §12 Limits), supp33.txt (§S2 Lemma 5.1 proof, candidates, Theorem S1; §S7 proof of S1;
Theorem S17). Model code copied to audit/B/model.py (original untouched). Scripts: audit/B/chk1.py–chk4.py.

## Verdicts

| Item | Verdict |
|---|---|
| B1 (finitely many zeros for every C ≤ 0; drop the proviso of Cor. 9.6) | **CORRECT** |
| B2 (ρ = η impossible when τη² > ρ; dynamics at ρ = η) | **CORRECT** (one wording fix) |
| B3 (C = 0, τη² > ρ via C ↓ 0 of Theorem S1, under (H)) | **CORRECT WITH FIXES**: the argument is valid, conditional on Theorem S1 and (H); the headline overstates how much is closed |

## B1: independent verification

- D(z) = z g(z,z) = −γ z F(z) + Cγρ^γ z^{2γ}, with F = Σ a_k n_k P_k^{−κ} from (S1). I checked this numerically against model.py
  (5 random parameter sets, agreement to 1e-16 relative).
- F(0) = τ(1−η) + (1−2τ) + τ = 1 − τη ≥ 1/2 (τ ≤ 1/2, η ≤ 1). For C ≤ 0 the second term of D is ≤ 0 for every γ ∈ (0,1),
  so D < 0 on some (0, z₀). The behaviour of R_τ near 0 (→0 for γ<1/2, finite at γ=1/2, →∞ for γ>1/2) does not enter: the
  argument uses only the sign of D, not R_τ. Checked numerically at γ ∈ {0.01, 0.3, 0.5, 0.7, 0.99}, C ∈ {0, −0.01, −1, −100}.
- Analyticity across z = 1: P₃ = ρz² + (1−z)² has discriminant −4ρ < 0, so P₃ > 0 on all of ℝ; on [0,1], P₁ ≥ P₂ ≥ P₃ > 0, and
  by continuity all three stay positive on an open J ⊃ [0,1]. At z = 1, P_k = ρ > 0 for every η (incl. η = 1) and every τ
  (incl. τ = 0, where only P₂ appears). ρ near 1 is harmless; only ρ > 0 is used. z^{2γ} is analytic on (0,∞). So D is
  analytic on (0, 1+ε), connected, and not ≡ 0 (negative near 0). Zeros in (0,1) lie in [z₀,1]; accumulation (including at 1)
  would force D ≡ 0. Correct. This is the same argument as the paper's own Theorem 9.4(a).
- Does Corollary 9.6 need more than finiteness? No. Theorem 4.2 assumes only finitely many zeros, explicitly allowing
  degenerate ones (§4.1, "They may be degenerate"); with L° = U° = ∅, Assumption 4.1(iii) is vacuous and (ii) is Lemma 5.2.
  Multiplicities are not needed.

Finding B1-1 (editorial, minor): if the proviso is dropped, also edit §12 (paper l. 5311, "provided D has finitely many zeros;
otherwise C = 0 is open") and Lemma 5.1's statement/Section S2 (state finiteness for every real C, or cite B1 next to Cor. 9.6).

## B2: algebra redone

- τ ≤ 1/2, η ≤ 1 give τη² ≤ η/2 < η, so τη² > ρ forces ρ < η; ρ = η is impossible there. Correct.
- τ > 0, ρ = η, C = 0: from (5.3), g(x,1)/γ = (C+τ)ρ^γ x^{γ−1} − (1−τ)(η−ρ)(…)^{γ−1} = τρ^γ x^{γ−1} > 0. No zero of h, so
  Theorem 4.2(ii) forces every e_i = 0. Checked numerically against model.py (200 random sets, relative error 4e−16).
- τ = 0, ρ ≤ η, C = 0: g = γQ₂^{γ−1}[(1+ρ−η)y − 1] ≤ γQ₂^{γ−1}(y−1) < 0 on (0,1)², so D < 0 on (0,1), Z = {0}, N = 1, no
  curve, and Prop. 3.4(b) with b = 1 sends every start in (0,1)² to (0,0). Grid check at ρ = η: max g on a 120² grid is
  −1.05e−5 < 0 over 200 sets. τ = 0, ρ > η: Prop. 9.3(c), h > 0. τ > 0, ρ ≠ η: Prop. 9.3(b) + Prop. 4.10, as in the paper.
- So the hypothesis "ρ ≠ η" in Cor. 9.6 is removable; the paper itself has the ρ = η computation (last lines of Prop. 9.3,
  and l. 3556).

Finding B2-1 (wording, minor): at τ = 0, ρ = η, C = 0, h ≡ 0, so the whole top edge y = 1 (and x = 1) is stationary.
"Every start converges to (0,0)" must say "every start in (0,1)²". B3's statement already does; B2's does not.

## B3: the limit argument

Step by step, what I checked:

1. Preliminaries. C = 0, τη² > ρ ⇒ τ > 0, ρ < τη ≤ (1−τ)η, so g₁₁ = γρ^{γ−1}[ρ − (1−τ)η] < 0; g extends continuously to (1,1)
   (Q_k(1,1) = ρ > 0), so D < 0 near 1 and 1 ∉ Z. With B1, 0 ∈ Z. If D has a zero, N ≥ 2 and ε₂ = −. Correct.
2. Proposition B3 (used to force γ < 1/2). I redid the identity τ(n₁+n₃) + (1−2τ)n₂ = sΔ + δ(1−τη) and the Bernoulli step:
   for δ < ρs, P₃^{−κ} < P₁^{−κ}(1 + 2κηδ/(ρs)) and n₃/(ρs) ∈ (−1,0) give n₃P₃^{−κ} > P₁^{−κ}(n₃ − 2κηδ); summing with
   n₁P₁^{−κ} and n₂P₂^{−κ} ≥ n₂P₁^{−κ} gives P₁^κF > sΔ + δ(1 − τη(3−2γ)). Correct, including the τ = 0 and τ = 1/2 edge cases.
   Since τη ≤ 1/2, τη(3−2γ) > 1 forces γ < 1/2, so μ = 0.23 is the right constant. Numerically: 19,749 random sets with
   ρ ≤ (1−τ)η and τη(3−2γ) ≤ 1, min F > 0 on a 20,001-point grid in every one.
3. Step 1 (limit). Valid as written. ε₂ = − gives R_τ > 0 on (σ₋−ε, σ₋), R_τ(σ₋) = 0; R_τ is analytic and non-constant there,
   so R_τ′ < 0 on a left neighbourhood; for every small C > 0 there is s_C < σ₋ with R_τ(s_C) = C, R_τ′(s_C) < 0, i.e. a
   candidate of the C-game in the supplement's sense (R_τ′ ≤ 0). The same at σ₊ under (H). Theorem S1 is stated for every
   C > 0 with the constant μ(γ) independent of C, so no uniformity beyond what the statement already gives is needed: for a
   fixed point with max ≥ σ₋ and min < σ₊, the point lies in K(s₋(C), s₊(C)) once t_C > min, and
   X_C = X₀ + Cγ²ρ^γ(xy)^{γ−1} → X₀ pointwise (linear in C, xy > 0). So X₀/γ ≥ μ; points with min = σ₊ follow by continuity
   of X₀ on (0,1]² (Q₃ > 0 there), approached from inside K×. Strictness is lost (≥ μ), which the report states; only X₀ > 0
   is used later.
4. Step 2 (replacing Step 1 of Theorem 5.5). Correct. Q₁ ≥ min{ρ,η} > 0 on the closed square (bilinear, corner values
   1, η, η, ρ), so T₁ is finite and continuous; c₂ = 1+ρ−η > 0, c₃ = 1+ρ > 0, ϱ₂ = ϱ₃ = ρ > 0, so T₂, T₃ ≥ 0 and continuous
   into [0, +∞] (+∞ where Q_k = 0 and a_k > 0). Y = X₀/γ is continuous into (−∞, +∞]; {Y > μ/2} is open and contains the
   compact closure of K×, hence a δ-neighbourhood. Points of the closure on the axes are limits of points of K×.
5. Step 3 (corners). Lemma 5.4 and Prop. 3.4 use no sign of C (only signs of D and Lemma 3.1). Lower corner: ζ₁ = 0,
   D < 0 on (0, σ₋). Upper corner: word for word Theorem 5.5 Step 2; (v,y) ∈ K_δ for y ∈ [v,1). W ⊂ K_δ. Correct.
6. Step 4. e_i < c_i ≤ σ₊ (c_N = σ₊ since ε_N = +; c_i ≤ ζ_i ≤ σ₊ otherwise); C = 0 > −τ and ρ < η, so Prop. 9.3(b) gives a
   down-crossing; (e_i,1) ∈ K× with a neighbourhood in K_δ; Prop. 4.10 excludes it. Correct.

Numerical check of the limit (Example B5 parameters γ = 1/50, ρ = 12/25, η = 1, τ = 1/2; chk1.py): at C = 0, zeros of D at
0.865990 and 0.947197; X/γ = −0.0641 near (1,1) and −0.0100 at (1e−6,1e−6) (both match the report). For C = 1e−2, 1e−3,
1e−4, 1e−6 the C-game has exactly one candidate s_C = 0.8446, 0.8635, 0.8657, 0.86599 → σ₋, and grid min of X_C/γ on
K(s₋,s₊) = 0.631, 0.542, 0.531, 0.530, converging to the C = 0 grid min 0.530 on K× (at (1, σ₋)). Edge check: q* = 0.96075
by (9.1), h(0.872)/γ = 0.5635 − 0.4700 > 0, as reported. A focused scan (4,500 sets, τ ∈ [0.42,0.5], η ∈ [0.9,1],
ρ ∈ [0.85,1]·τη², log-uniform γ ≤ 1/2; chk3.py) found 20 sets with zeros, all with exactly two sign changes, no near-touch
points, 0 violations of X/γ ≥ 0.23 on the cross grid (smallest ratio to μ: 1.85). A broader scan (chk2.py, 4,500 sets) found
no zeros at all. Grid evidence only.

Findings:

- B3-1 (moderate, REPORT §1 headline and (u3)). "Closed for all parameters, up to one degenerate configuration" overstates.
  (H) can fail in two ways: (i) ε_N = −, i.e. the top zero is a touch point with D < 0 on both sides (this includes every
  case N = 2, since D < 0 near 1); this exclusion is inherited from Theorem 5.5 and is already listed in §12; (ii) σ₊ is a
  touch point with D > 0 on both sides; this one is new at C = 0, because Theorem 6.1 covers it for C > 0 (it is a
  candidate) but the approximating games have no candidate near it. (H) is not proved, and "N = 3 always" is grid evidence
  only. Say: "proved whenever the zeros of D are simple; open in two degenerate touch-point configurations".
- B3-2 (minor, inherited). Everything rests on Theorem S1 holding for arbitrarily small C > 0 at the same (γ,ρ,η,τ), which
  its statement claims. I did not and cannot re-verify the computer-assisted part; the report says so honestly (u1). The
  proof of S1 for γ < 1/2 (Theorem S17) uses candidates with F(s) = Cρ^γ s^{2γ−1} → 0 as C ↓ 0, so the relevant boxes are
  those near F = 0; a theorem stated for all C > 0 must cover them, but this is exactly where a covering defect would bite.
- B3-3 (minor, add a sentence). For C > 0 and γ < 1/2 the approximating game has an extra sink near 0 (R_τ → 0 at 0;
  at C = 1e−2 it sits at 0.0165), so its lowest attractor is not (0,0). This is harmless because only S1's cross bound is
  borrowed, not the dynamics of the C-game, but a reader will ask.
- B3-4 (observation, not an error). For γ ≤ γ₁, Theorem S15 (at most one candidate for C > 0) together with (H) forces
  σ₋ = σ₊, i.e. N = 3 at C = 0; otherwise s_C and t_C would be two candidates. So N ≥ 4 can only occur for γ₁ < γ < 1/2.
- B3-5 (minor, REPORT §3b). The reported grid minimum on the cross for B5 (0.5395 at (0.864, 1)) is grid dependent; with
  σ₋ inserted into the grid I get 0.530 at (1, σ₋). No effect on any claim (μ = 0.23).

## What was not checked
The interval certificate czero_example_interval.py (Example B5) and the report's scan scripts were not run or audited.
Theorem S1's computer-assisted proof was treated as a black box.
