# Audit D — "Theorem A" (corner criterion for cooperativity), REPORT.md §2 and §3.1

## Overall verdict: CORRECT WITH FIXES

The mathematics of Theorem A (i)–(v) and its proof in §3.1 are correct. I re-derived every step and
found no gap. The numerical and interval checks below agree with every part. The fixes needed are
about wording and scope, not about the mathematics. The most important one is finding 1: Ξ > 0 does
**not** extend Table 2's "by hand" rows. Those rows are margins, not positivity.

## Findings

1. **(Medium; scope) REPORT §1 ("moves a region … in Table 2 (for positivity)"), §5(b), Corollary.**
   Paper Table 2 (l. 1422ff) and §6.1 "By hand" (l. 1509ff) are about the *margin* µ(γ) on X/γ
   (0.23, or (1−γ)/4), not about the sign of X. Theorem A gives only the sign. Near the boundary
   there is no margin at all: X(1,1)/γ = ρ^(γ−2)Ξ → 0 as Ξ ↓ 0. So the "by hand" rows of Table 2
   cannot be relabelled "Ξ > 0". Only Lemma 5.2, which is a sign statement, can be upgraded.
   The report concedes this under "Risks", but the headline and §5(b) still say otherwise.
   **Fix:** confine the claim to Lemma 5.2 and to the sign of X, and remove "Table 2" from the headline.

2. **(Low) Theorem A(iv), "empty information if Q° ≥ η".** This is inaccurate. With
   T = (Q°−ρ)/min{η−ρ,(1−ρ)/2}, the triangle u+v < T rules out nothing only when T ≥ 2, that is,
   (essentially) when Q° ≥ 1. For η ≤ Q° < 1 it still excludes part of the square. It is just no
   longer a small neighbourhood of (1,1).
   **Fix:** "vacuous if Q° ≥ 1; no longer confined near (1,1) once Q° ≥ η".

3. **(Low) Theorem A(ii), the parenthetical about C = 0.** The equivalence "X > 0 on (0,1]² ⇔ Ξ > 0"
   holds for every C ≥ 0; the proof never uses C > 0. The equality case also holds for every C ≥ 0:
   if Ξ = 0, then h(ρ) = −Cγρ^γ ≤ 0, so by (iii) X ≥ X(1,1) = 0, with equality only at (1,1).
   As written, the text suggests both facts are special to C = 0. Also, "cooperativity fails
   exactly when Ξ ≤ 0" should say that at Ξ = 0 failure means only a single zero at (1,1).

4. **(Low; exposition) §3.1 Step 3.** The sentence "h(1) = h(m) = 0 would need b = a and bm = a,
   i.e. m = 1" is muddled, but the conclusion is right. A cleaner argument: for a > 0, h strictly
   increases on (0, Q^] and strictly decreases on [Q^, ∞). So on [m,1], h(Q) > min{h(m),h(1)}
   at interior points. If h(1) > 0 ≥ h(m), the minimum is attained only at m. If b ≤ a, then
   Q^ ≥ (2−γ)/κ > 1 and h is strictly increasing.

5. **(Info) Hidden hypotheses that are in fact supplied.**
   - Step 4 (h(ρ) ≤ 0 branch) needs Q1 ≥ ρ, hence ρ ≤ η. The proof gets this from
     ρ < τη² ≤ η/2, which uses τ ≤ 1/2 and η ≤ 1. It is correctly stated.
   - (v) assumes ρ ≤ η. For ρ > η we have ρ > τη², so Lemma 5.2 already covers that case; no gap.
   - (iv) uses strict "<" in the triangle, which needs C > 0. That is assumed.

6. **(Info; novelty) Not in the paper or the supplement.**
   - Paper Lemma 5.2 (l. 1081) states only the sufficient condition: "If C ≥ 0 and τη² ≤ ρ, then
     X > 0 on (0,1]²". After (5.2) it adds only "When τη² > ρ, sharing can reverse the sign of X".
   - Supplement §S3 (l. 332) restates (5.2) ("it does not assume ρ ≥ τη²") but gives no corner
     criterion.
   - The proof of Theorem 5.5 (l. 1324–1326) uses the corner values 1, η, η, ρ of Q1 only to get
     Q1 ≥ min{ρ,η}.
   - Neither document contains the corner formula, "X(1,1)", or the statement that the minimum is
     at the corner.
   - I could not check the report's quotes from the 191-page notes, because that file was not
     given to me.

## Independently verified

- **(5.1).** I expanded Q_k = c_k xy + α_k x + β_k y + δ_k and computed
  Q_k c_k − ∂xQ_k ∂yQ_k = c_kδ_k − α_kβ_k. This gives ϱ = (ρ−η², ρ, ρ) and c = (1+ρ−2η, 1+ρ−η, 1+ρ).
  I also checked ∂x∂y Q^γ = γQ^(γ−2)[κϱ + γcQ], and that the risky term (s r′(s))′ = Cγ²ρ^γ s^(γ−1).
  Numerically, (5.1) matches model.py's X to 5e-16 (relative) and a finite-difference ∂x∂y of
  J = Σ a_k w(Q_k) + r(xy) to 1e-6, at 3000 random points.
- **(5.2).** For k = 2, 3 the terms a_k[κρQ^(γ−2) + γc_kQ^(γ−1)] are decreasing in Q: a_k ≥ 0
  (since τ ≤ 1/2), c_2 = 1+ρ−η > 0 and c_3 > 0. Also Q2 ≤ Q1 and Q3 ≤ Q1, since
  Q1−Q2 = ηx(1−y) ≥ 0 and Q2−Q3 = η(1−x)y ≥ 0. The sums are Σa_kϱ_k = ρ−τη² and
  Σa_kc_k = 1+ρ−η. So Theorem A(i) holds.
- **Corner values.** Q1 at (0,0), (1,0), (0,1), (1,1) is 1, η, η, ρ. Because Q1 is bilinear, it is a
  convex combination of these with weights (1−x)(1−y), x(1−y), (1−x)y, xy. So Q1 > ρ off (1,1)
  when ρ < η.
  - On [0,s]×[0,1] the corner values are 1, 1−s(1−η), η and m(s), so min = m(s) when ρ ≤ η.
  - In terms of u = 1−x, v = 1−y: Q1 = ρ + (η−ρ)(u+v) + (1+ρ−2η)uv (checked at all four corners).
    The bound uv ≤ (u+v)/2 then gives the (1−ρ)/2 slope.
- **Shape of h.** h′ = Q^(γ−3)[(2−γ)a − κbQ]. The cases a ≤ 0 and b ≤ a are handled correctly, as
  is the identity ρ^(2−γ)X(1,1)/γ = Ξ (checked by algebra and to 1e-8 in every random sample).
- **"Iff", both directions, including Ξ = 0.** If Ξ ≤ 0, then X(1,1) ≤ 0. If Ξ > 0, then either
  h(ρ) > 0, so h(Q1) > 0, or h(ρ) ≤ 0, so X ≥ X(1,1) > 0.
  - Numerical check at Ξ = 0 (C = C_coop) for five parameter sets, including γ = 0.999 and η = 0.3:
    differential evolution finds min X = X(1,1) = 0 (to 1e-14), attained at (1,1).
  - Also at C = 0 with Ξ = 0 (ρ = 0.366…): min ≈ −1e-13.
- **Optimiser test (num.py, num2.py).**
  - 4000 random sets: γ includes ranges near 0 and near 1; η includes values near 0 and η = 1;
    τ ∈ {0, 1/2, uniform}; C ∈ {0, small, large}. Minimiser: L-BFGS-B with 19 starts, including
    (1,1), the edges x = 1 and y = 1, and points near (0,0).
  - Results: 0 violations of (ii) (831 sets had Ξ ≤ 0), 0 of (iii) (880 sets had h(ρ) ≤ 0),
    0 of (iv) and 0 of (v), from 40 random points per set (30% on the edge x = 1).
  - A further 300 sets with h(ρ) ≤ 0, minimising X − X(1,1) by differential evolution:
    worst relative gap −1.8e-16 (rounding), always at (1,1).
- **Interval certification (cert.py, mpmath.iv, 30 digits).** For each set I certified
  X(x,y) ≥ X(1,1) on all of (0,1]², using adaptive boxes.
  - Away from the corner: a rigorous lower bound per box. It uses the exact range of each bilinear
    Q_k, monotonicity of the k = 2, 3 terms and the risky term, and an interval evaluation of the
    k = 1 term on Q1 ≥ min{ρ,η}.
  - Corner box [1−d,1]²: sup ∂X/∂x ≤ 0 on the box and sup ∂X/∂y ≤ 0 on its edge x = 1. The
    derivative formula matches finite differences to 7e-10.
  - Certified (γ, ρ, η, τ, C):
    - (0.5, 0.2, 1, 0.5, 1)
    - (0.25, 0.28, 1, 0.5, 0)
    - (0.1, 0.05, 0.7, 0.5, 2)
    - (0.9, 0.05, 1, 0.5, 5)
    - (0.005, 0.25, 1, 0.5, 0.4659): Example 5.3; X(1,1)/γ = −3.9452
    - (0.3, 0.01, 0.3, 0.4, 0)
    - (0.7, 0.1, 0.8, 0.3, 10)
    - (0.3, 0.3, 0.9, 0.5, 0.2)
    - (0.25, 0.28, 1, 0.5, 0.62874): the touch example of §6.2; X(1,1)/γ = −1.23474, matching the
      paper's "≈ −1.23" and the report's −1.2347
  - Negative controls with h(ρ) > 0, (0.5, 0.4, 1, 0, 1) and (0.5, 0.6, 1, 0.5, 0), correctly fail
    to certify: there the corner is not the minimum. So the certifier is not vacuous.
  - Example 5.3 also gives X(0.172, 0.167) = −2.62e-4, matching the paper, and Q° = 199, matching
    the report.
- **Corollary.** I checked ρ_A, including that ρ_A < τη² for τ > 0: Ξ at C = 0 and ρ = τη² equals
  γτη²(1 − η + τη²) > 0. I also checked the values γ = 0.1 → 0.475 and γ = 0.5 → 0.366, and the
  limits γ → 0 and γ → 1 (≈ √(τκ) at η = 1). C_coop is correct.

## Files

All in <scratch>/audit/D/:

- model.py: a read-only copy of the project's model code
- num.py: formula checks and the random optimiser test
- num2.py: differential evolution and the Ξ = 0 cases
- cert.py: the interval certifier
- cert_check.py: the negative controls
- dcheck.py: the derivative check
