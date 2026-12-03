# Audit A: refinement passes r1–r4 of the Theorem 9.22 (now 9.23) cover — 3 Dec 2026

Fresh-context AI audit. The subagent could not write files; this is its returned report, saved by the main session. Scripts, logs and JSON results are in this folder.

**Bottom line:** nothing breaks the theorem. Own checker (`indep_check.py`, mpmath.iv at 113 bits, powers as exp(e·log b), exp/log widened by 2^-100) proved ALL 956,076 boxes of logs/cover_union_r4.json: 0 unresolved, 0 refuted (5,473 s). Smallest relative margin 4.1e-8; 81 boxes below 1e-5.

- Verifier cover_verify_mpfr.py matches Lemma 9.21 condition by condition; directed rounding; N, M read correctly (r4: 322,465 at 16/40, 351,822 at 64/160).
- Stratified sample of 2,370 boxes: all proved. Controls (α×1e3, σ×1e-3, p=1, p=pmax, θ=0.9999, box widened in γ): 100/100 fail each.
- Union: exactly main+r1+r2+r3+r4; 0 duplicates, 0 overlaps (exhaustive within root cells); all in D. Volume share 0.982682 (own quadrature); Monte Carlo 0.98284, 95% CI [0.98262, 0.98306].
- 500 random points of the union with C uniform / near 0 / near its lower limit: unscaled hypotheses of Thm 9.13 + Prop 9.18' hold at 50 digits, 500/500 (min margins Gc 0.095, X* 0.024, Kc* 0.077).

Discrepancies and actions (3 Dec):
1. Major (text): the 563-point check covers first-run boxes only and hard-codes N=16/M=40. → Text now says "boxes certified by the first run" and reports this audit's 500-point check.
2. Minor: no script reproduced cover_controls_r*.log. → code/cover_controls.py added; re-run on r4: 200 boxes, 0 wrongly certified (110 with N=64).
3. Minor: r1–r3 verified with the verifier before its 15:05 edit (no history). Mitigated by this audit's full re-proof.
4. Minor: 357 certified boxes have zero admissible volume (float tie at ρ=(1−τ)η). → stated in the proof; they add no volume.
5. Minor: α, σ, ℓ > 0 enforced only by assertions. Not changed.
Not checked: correct rounding of mpmath iv.exp/log (widened as a safeguard); proofs of Thm 9.13, Prop 9.18', squares, genbasins; search code.
