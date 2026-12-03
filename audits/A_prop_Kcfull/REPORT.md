# Audit of Proposition prop:Kcfull (Kc**) and its verifier — 3 Dec 2026

Fresh-context AI audit (the subagent could not write files; this summary of its returned report was saved by the main session).

**Verdict: no fatal or major errors.**

1. Proof line by line: formula for X/γ, signs of f3', f2', monotone terms of f1, all Q bounds, mirror case, L non-increasing, pieces, piece 0 via the ratio argument — correct. (Kc*) ⇒ (Kc**) holds (Q^- = η(1−x) ≥ q1), also in scaled form. τ=1/2 and η=1 harmless.
2. Scaled form after lem:Cfree: correct (substitution only lowers L).
3. Code: cover_verify_mpfr_full.py implements the scaled (Kc**) exactly, including piece indices; directed rounding throughout; Q1 interval is sound but looser than the text. Accepting old-chain failures "K*", "q", "r" is sound because those checks come after p, ell, alpha size, theta, Xs and all Gc_j.
4. Pointwise test (X by high-precision mixed central difference of U, not eq:X): 44,800 evaluations incl. edge cases, both orientations, 0 failures; smallest relative gap 1.2e-13 at x≈9e-14, u/r = 1−1e-14 — the bound is asymptotically tight.
5. Re-verification with own mpmath.iv (200 bits, powers as exp(e log b)): 100/100 sampled and all 442 t5 boxes pass. Controls α×1e3, σ×1e-3, p=1 fail 40/40; M=1 fails 39/40. Inflating B: ×1.02 fails 4/60, ×1.1 17/60, ×3 59/60 (thin margins). Old (Kc*) verifier fails 59/60 t5 boxes (they genuinely need Kc**).

Minor (all applied 3 Dec): M1 drop redundant "x1<1"; M2 say where η≤1 is used; M3 the "2e-4 smallest gap" overstated slack — replaced; M4 comment on check-order dependence added to cover_verify_mpfr_full.py; M5 mirror case wording.

Not checked: other steps of thm:miduniform; outward rounding of mpmath iv.exp/iv.log (assumed); full cover and volumes; diag_K2.py's 23/29 and 25/29.

Scripts and logs in this folder.
