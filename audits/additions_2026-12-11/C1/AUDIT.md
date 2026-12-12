# Audit of C1 and C1′ (fable/C_delay_noise/REPORT.md)

Referee: fresh-context adversarial audit, 11 Dec 2026. I did not read the agent's reasoning, only REPORT.md, the paper, and the outputs of its scripts. All the numbers below come from my own code: `indep.py`, `indep_lib.py`, `twod.py`, `twod_eta.py` and `c1prime.py`, all in this folder. That code implements (2.1), (2.2) and (2.4) directly and does not import model.py.

## Overall verdict

- **C1: CORRECT WITH FIXES.** The mathematics carries over to general w. The fixes are to the statement: how ε is defined, the admissibility of c*, the L = 0 example, and the report's "only two places" claim.
- **C1′: GAP.** The limit formula is right, and I confirmed it numerically for three parameters. But REPORT.md contains no written uniformity argument, and the result is false as literally stated for "any C¹ parameter" and every ε ∈ (0,1]. It needs extra hypotheses and a restriction to ε ≤ ε₀. With these, the proof sketched below goes through.

## Findings

### 1. [minor] Where the proof of Theorem 10.3 uses power weighting

The report says power weighting enters in only two places. That is an undercount. Going line by line through the proof (paper87.txt lines 4198–4395; source manuscript/sections_new.tex around line 688), the places are:

1. The proof fixes w(q) = q^γ and writes Γ = γρ^γ z^{2γ}.
2. It uses D = Γ(C − R_τ), which is (2.6) and holds only for power weighting.
3. Assumption 10.2 is stated with R_τ, and the text defines R_τ(1) = [η(1−τ)−ρ]/ρ, a power-only formula. The proof itself never uses R_τ(1).
4. It uses D_ε = D_0 + εΓ.
5. It uses Ψ_ε ≥ Ψ_0 ≥ 0. This needs Γ > 0.
6. Outside N_r it uses "D_0 = Γ(C* − R_τ) is continuous and positive away from z̄".
7. It applies Taylor's theorem to R_τ (b_r^−, b_r^+, B̂, and R_τ′(z̄) = 0).
8. It uses the constant Γ(1), and "Γ is increasing" to get 3rΓ(z)b_r^− ≤ c_Δ.
9. It uses Γ(z) ≥ Γ(z̄−r) in A_r^−.
10. The diagonal lower bound writes ṁ = S m(1−m)²Γ(m)(ε + C* − R_τ(m)) and uses A_r^+.
11. It uses the limits A_r^± → z̄(1−z̄)²Γ(z̄) and b_r^± → b.
12. The ε of the statement is C − C*, and C is defined only for power weighting, in (2.3).
13. The Lean formalisation covers power weighting only. The paper says Lemma 10.1 is "formalised only for power weighting", so the general-w version has no formal check.

All thirteen are instances of three facts, and each fact holds for general w under (Ls) (finding 3):

- the factorisation D = Γ(c − R^w);
- Γ > 0 and Γ increasing;
- R^w is C² near z̄.

So the conclusion survives, but the report's count is wrong. Item 12 has to change in any general statement.

### 2. [OK] Lemma 10.1 and Lemma 3.1 hold for general w

Lemma 10.1 is stated with L(q) = min{(qw′)′, −((1−q)w′)′} for a general w satisfying (Ls). Its proof calls the proof of Lemma 3.1 (Appendix A, (A.1)), which is written for general w and uses only (Ls) and w ∈ C².

I re-derived the bracket bounds:

- If w″ ≥ 0, then because Q♯ ≤ 1, the bracket is at most −w′ + (1−Q)w″ = ((1−q)w′)′ ≤ −L.
- If w″ < 0, then because Q♯ ≥ 0, the bracket is at most −w′ − Qw″ = −(qw′)′ ≤ −L.

I also checked Δ = F(0) − F(s*) and the endpoint y = 1, which the appendix handles for both η > 0 and η = 0. The only power-specific statement about Lemma 10.1 is the Lean remark.

### 3. [OK] The decomposition D = N + cΓ, and Γ positive and increasing

From (2.2), the risky part gives z²r′(z²) = [(G−S)ρz²w′(ρz²) − λL(1−ρ)z²w′((1−ρ)z²)]/S. So:

- D = N + cΓ, with c = (G−S)/S and Γ(z) = h(ρz²), where h(q) = qw′(q);
- N = zV_x(z,z) − (λL/S)(1−ρ)z²w′((1−ρ)z²), which does not depend on G.

Hence c is a free parameter that enters only linearly, through a Γ that does not depend on c.

Γ is positive and increasing:

- Γ′(z) = 2ρz h′(ρz²) > 0 by the first part of (Ls), because ρz² ∈ (0,1).
- Γ > 0 because w′ > 0 on (0,1) (Lemma A.2, last paragraph).

If w ∈ C³(0,1), then N and Γ are C², so R^w = −N/Γ is C² on (0,1). R^w(1) is finite, because all Q_k and ρ lie in (0,1) at (1,1).

For power weighting, R^w = R_τ + (λL/S)((1−ρ)/ρ)^γ. The two differ by a constant, so they have the same z̄ and the same b. I confirmed numerically that β = D_0″(z̄)/2 = Γ(z̄)b (0.254221412087 on both sides). Γ(1) = h(ρ) is finite, and monotonicity of Γ could be replaced by a min/max over the window anyway.

### 4. [OK, plus one typo in the extraction only] The inner-region step, compactness, and the lower bound

**The inner bound.** From m = ze^{−s} we get |m − z| ≤ zs ≤ s. With |z−z̄| ≤ r and s ≤ r:

(|z−z̄| + s)² = (z−z̄)² + 2|z−z̄|s + s² ≤ (z−z̄)² + 3rs.

This is correct. The absorption step works because Γ(z) ≤ Γ(1) and c_Δ ≥ 3r₀Γ(1)B̂. Then:

- Γ(z) ≥ Γ(z̄−r);
- m ∈ [z̄−2r, z̄+r];
- c_Δ is valid because m ≥ z̄ − 2r > m₀.

**Compactness at the M = 1 edge.** On K = {m₀ ≤ m ≤ m₁, m ≤ M ≤ 1}:

- z ≤ √m₁ < 1;
- Q₃ ≥ ρm₀² > 0;
- Q₁ ≤ 1 − (1−ρ)m₀ < 1 at y = 1.

So Δ is continuous on K, and positive off the diagonal, by the y = 1 case of the appendix. Hence Δ_min(r) > 0 on K ∩ {s ≥ r}. The edge M = 1 is never reached by trajectories, and including it is harmless.

**Range of z.** In the text extraction, z appears to lie in [m₀, m₁]. The LaTeX source correctly says z ∈ [m₀, √m₁]. Assumption 10.2 covers [m₀,1], so this is fine.

**Lower bound.** The lower bound is general. It needs only a C² Taylor bound on the diagonal, which is invariant.

**ε ≤ 1.** The restriction ε ≤ 1 is never used. K₀(r) is independent of ε because D_ε ≥ D_0.

### 5. [MAJOR for C1′] Uniformity in the unfolding parameter is not automatic

For c, uniformity comes free: D_ε = D_0 + εΓ ≥ D_0 for every ε, and Δ does not depend on c. For a general μ, both facts fail.

**First failure: ∂_μD can be negative away from z̄.** For μ = η, α or τ, it can even be negative at z̄ in the raw direction: at the Prelec ghost, ∂_ηD(z̄) = −0.155 and ∂_αD(z̄) = −0.0123. So D_ε ≥ D_0 is lost. For ε of order one, new zeros of D_ε may appear in [m₀,√m₁], and then sup T_ε = ∞. The bound "for every ε ∈ (0,1]" with K₀ independent of ε is therefore false in general. It has to become "for ε ∈ (0, ε₀(r)]".

**Second failure: Δ depends on μ.** When μ is τ, η, ρ or a parameter of w, Δ = Δ_μ, so Δ_min and c_Δ depend on μ.

**Sufficient hypotheses** (my proposal, which I believe closes the gap):

- (H1) For every μ in a closed interval I around μ*, the model at μ lies in the paper's class: w_μ satisfies (Ls), a_k ≥ 0, τ ≤ ½, and the risky part depends on xy only. Then Lemma 10.1 holds for each μ.
- (H2) D(z,μ) is C² in z, with D, D_zz and ∂_μD jointly continuous near ({z̄} or [m₀,√m₁]) × I. Δ(x,y,μ) and L_μ(q) are jointly continuous on K × I and on compact sets of q × I.

"C¹ in μ" pointwise in z is not enough. The uniform expansion D_ε(z) = D_0(z) + ε(a + o(1)) near z̄ needs ∂_μD to be jointly continuous.

**The repaired argument.** Under H1 and H2:

- c_Δ = (1−τη)m₀ inf_{μ∈I} L_min(μ) > 0;
- Δ_min(r) is uniform over I by joint continuity;
- outside N_r, D_ε ≥ d(r) − Cε, so Ψ_ε > 0 once ε ≤ ε₀(r);
- inside N_r, use D_0(z) ≥ β_r^−(z−z̄)² directly. This replaces Γ·b, so the 3rs absorption becomes 3r·max D_0″/2 ≤ c_Δ.
- Then D_ε ≥ D_0 + ε(a − η′) on the window, and m stays non-decreasing for ε ≤ ε₀.

This gives lim √ε sup T_ε = π/(S z̄(1−z̄)²√(aβ)).

REPORT.md says only "adds one uniformity step" and does not write it out. As delivered, C1′ is therefore unproved, although it is fixable.

### 6. [minor] The statement of C1 needs these edits

- (a) Define ε = c − c*, where c = (G−S)/S. The paper's C exists only for power weighting. For power weighting the two definitions agree, because C = c − const.
- (b) The model requires G > S, so the theorem is non-vacuous only if c* = R^w(z̄) > 0. Either add c* > 0 as a hypothesis, or say that c is treated as a real parameter.
- (c) Regularity: w ∈ C³(0,1) is enough for R^w ∈ C². That is all the proof of 10.3 needs; Theorems 10.5 and 10.7 need more, as REPORT.md itself notes.
- (d) Assumption 10.2 should be restated with R^w on [m₀,1], including the value at 1. No other extra hypothesis is needed for 10.3.

### 7. [minor] The Prelec example lies outside the model's standing assumptions

The example uses L = 0, but §2 assumes L > 0. The mathematics is unaffected, but it is not a model instance. I checked that the example survives a small loss:

- **L = 0.001** (λ = 2.25, everything else the same): z̄ = 0.866285921920678, c* = 3.89695694795301, b = 11.7635458250358, κ* = 2720.71061463492.
  - min(c* − R) off a 0.005-neighbourhood of z̄ on a 20,000-point grid of [0.35,1) is 2.9×10⁻⁴ > 0.
  - R(1) = 3.6165 < c*.
  - √ε T_ε/κ* = 1.0000021 at ε = 1e−12.
- **L ≥ 0.005**: the maximum of R moves to z → 1, and the ghost disappears.

So the example should use L = 0.001 or similar. This is a grid check, not a proof.

## What I verified independently

**κ* for Prelec at L = 0.** My own implementation gives:

- z̄ = 0.861009077398621
- c* = 3.87527014569233
- b = 11.7416636474142
- Γ(z̄) = 0.0216512259013158
- κ* = 2545.78637674397

These agree with REPORT.md to all printed digits.

**Diagonal passage time by my own quadrature.** The ratio √ε T_ε/κ* is:

| ε | ratio |
|---|---|
| 1e−4 | 1.018640 |
| 1e−6 | 1.001924 |
| 1e−8 | 1.000193 |
| 1e−10 | 1.0000193 |
| 1e−12 | 1.0000019 |

The error falls like √ε, which is consistent.

**Full 2D ODE in logits** (LSODA, rtol 1e−10), from 91 starts with min p ≥ 0.35. The grid includes M = 0.9999 and points near z̄. At ε = 1e−4 and 1e−6:

- The worst start is the diagonal (0.35,0.35).
- √ε T at the diagonal is 2593.239 and 2550.683. This matches the quadrature (2550.6834) to ODE tolerance.

**C1′ formula on the diagonal, Prelec ghost, three unfolding parameters.**

| Parameter | a | κ_pred | Ratio at ε = 1e−10 |
|---|---|---|---|
| μ = −η | 0.155 | 951.4866 | 1.000052 |
| μ = τ | 0.0776 | 1344.9302 | 1.000037 |
| μ = −α (the Prelec parameter) | 0.0123 | 3382.8762 | 1.000017 |

In each case the error decays like √ε.

**2D check under the η-unfolding** (55 starts): at ε = 1e−4 and 1e−6 the worst start is again the diagonal, with ratios 1.0451 and 1.0051.

**Not checked:**

- the 2D sup with an unfolding parameter at very small ε;
- that Assumption 10.2 holds exactly, rather than on a grid;
- C2;
- Theorems 10.5 and 10.7 for general w.
