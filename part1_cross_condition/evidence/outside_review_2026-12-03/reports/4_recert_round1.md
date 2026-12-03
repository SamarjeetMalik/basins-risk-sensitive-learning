Completed an independent check using the paper’s equations and a separately written checker with `python-flint`/Arb outward-rounded interval arithmetic. I did not use the supplied verifiers or `cap/verify_p1.py`.

Formula check against `paper/main.pdf` [file citation; local path removed]:

- Equation (2.1): matches exactly.
- Equation (2.6): matches exactly, including the factor `z^(1−2γ)/ρ^γ`, weights, and derivatives.
- Equation (5.1): the paper writes `X`, with first term `Cγ²ρ^γ(xy)^(γ−1)` and an overall `γ` on the sum. Dividing by `γ` gives your stated `X/γ` formula exactly.
- The derivative formulas for `Q₁,Q₂,Q₃`, and the `c_k` and `ϱ_k` values also match.

I sampled 10 code-4 boxes without replacement from each run, using seed `20261203`. No additional low-γ oversampling was used. Subdivision limit was depth 14, with a 2-second limit per box. `C` was bounded below by `max(inf Rτ(s), 0)`.

| Run | Sampled | Proved | Not resolved | Refuted |
|---|---:|---:|---:|---:|
| hi_B1_00 | 10 | 9 | 1 | 0 |
| hi_B1_01 | 10 | 9 | 1 | 0 |
| hi_B1_02 | 10 | 8 | 2 | 0 |
| hi_B1_03 | 10 | 8 | 2 | 0 |
| hi_B1_04 | 10 | 7 | 3 | 0 |
| hi_B1_05 | 10 | 5 | 5 | 0 |
| hi_B1_06 | 10 | 2 | 8 | 0 |
| hi_B1_07 | 10 | 3 | 7 | 0 |
| hi_B1_08 | 10 | 3 | 7 | 0 |
| hi_B1_09 | 10 | 4 | 6 | 0 |
| hi_B1_10 | 10 | 0 | 10 | 0 |
| hi_B2_00 | 10 | 10 | 0 | 0 |
| hi_B2_01 | 10 | 9 | 1 | 0 |
| hi_B2_02 | 10 | 9 | 1 | 0 |
| hi_B2_03 | 10 | 8 | 2 | 0 |
| hi_B2_04 | 10 | 7 | 3 | 0 |
| hi_B2_05 | 10 | 7 | 3 | 0 |
| hi_B2_06 | 10 | 6 | 4 | 0 |
| hi_B2_07 | 10 | 4 | 6 | 0 |
| hi_B2_08 | 10 | 5 | 5 | 0 |
| hi_B2_09 | 10 | 1 | 9 | 0 |
| hi_B2_10 | 10 | 5 | 5 | 0 |
| **Total** | **220** | **129** | **91** | **0** |

Thus, this independent sample produced 129 interval proofs, 91 unresolved boxes, and no refutations. The unresolved cases are not evidence of failure. This is a sample-level re-certification result only; it does not establish the full theorem, box coverage, or the correctness of the original proof.
