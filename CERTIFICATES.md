# Certificate files (archived separately)

These files are too large for GitHub (limit 100 MB per file). They are deposited at Zenodo: **[doi:10.5281/zenodo.24867346](https://doi.org/10.5281/zenodo.24867346)** (resolves to the latest version). In that record, the cover files below are in `thm9_23_cover_certificates.zip` and the Theorem 6.1 box files in `thm6_1_box_files.zip`.

## Theorem 9.23 (Section 9), certified box lists, in `part2_corners_and_delays/logs/`

| File | Bytes | SHA-256 |
|---|---|---|
| cover_run_main.json | 7,317,519 | f984aa2b8e41568799048fa84de9d71e4704a85f84cd1e6978a6d09196da98a1 |
| cover_refine_r1.json | 20,421,799 | 214b7e8e6eb8db379cf6ca934636bd3ddbbb5780db8626b156b176095c63b749 |
| cover_refine_r2.json | 49,939,958 | 425a12db66ce0f0bb4b6a377f604df96142aab9c1d3e211abc53e09e53bdb4c8 |
| cover_refine_r3.json | 90,514,003 | 82556d1c30486a7c843e5825b74b0b9ddfc41b46d2b7ff5ad07ae73d611ff04d |
| cover_refine_r4.json | 287,446,014 | a7caae608786f28686844cb8bc2fddc0169082592c24783c6323ca8c9a716655 |
| cover_union_r4.json | 241,557,125 | f86f83e07a124ce9ab3a0024a963cbec736fcfe26ff7aa70538a4aac72210bad |
| cover_refine_r5.json | 353,155,123 | e972c9fbefd49f88dc5c9e68ab4a058c47965afa91fb19eb082b55603ebc606e |
| cover_union_r5.json | 480,321,521 | 415d140568c267b3e87dc678bdb4a2c3e33a076defcc068fa3e488bc05937fbc |

(`cover_run_main.json` is also in the repository.) `cover_union_r5.json` is the union used in Theorem 9.23 (1,831,005 boxes, 99.57% of the admissible volume).

## Theorem 6.1 (Section 6), saved interval boxes

113 files `*_leaves.npz`, about 4 GB in total, listed with their SHA-256 in `part1_cross_condition/BOX_FILES_SHA256.txt`, at the paths given there.

**Note on the paths in `BOX_FILES_SHA256.txt` (corrected 14 Dec 2026).**
- The listed paths have the form `evidence/<dir>/as_run/runs/…`. They do not exist in this repository.
- They are the paths inside the Zenodo archive `thm6_1_box_files.zip`. On the author's machine the same files are in `ec2027/<dir>/as_run/runs/`.
- On 14 Dec 2026 an AI audit recomputed the SHA-256 of all 113 files from the author's machine, and they matched. It did not check the Zenodo copy, because it had no network access.

## Small certificates in `part2_corners_and_delays/code/` (14 Dec 2026)

| Script | Result | What changed on 14 Dec 2026 | Log | SHA-256 of script |
|---|---|---|---|---|
| `mid_H_interval.py` | Cor 9.12 (C3), (C5) | **Rounding fix.** In step C3b the upper x-edge φ(u) = min(u²/2, 1/20) was rounded to nearest at 53 bits. In 21 of the 64 strips it fell below the exact value, leaving slivers narrower than 10⁻¹⁹ uncovered. The edge is now an outward-rounded upper bound (`phi_up`), and the script checks the coverage in exact rationals. The re-run is CERTIFIED with the same 111 boxes. A control with the old edge fails the coverage check. The original is kept as `mid_H_interval.pre_roundingfix_2026-12-14.py`, with its log. | `logs/mid_H_interval.log` | 7db7ed889b88e76caad7d84cb84ee5806e6cc5a2e16f88d279da7d334b208ebc |
| `ghost_interval.py` (new) | Assumption 10.2 in the worked example of §10 | New. It certifies R″<0 on W, a sign change of R′ across W, and R < R(z₀) on [0.0499, 1] ∖ W (1 + 562 + 572 boxes) in mpmath.iv at 30 digits. Its logic is the run archived by the audit as `ghost_interval_lead.py` (SHA-256 22863e4b…); only the docstring was added, and the output is identical. | `logs/ghost_interval.log` (SHA-256 0c25666a…) | 13888068f0437d2291d941ddf5058ff82e50f988560645fdbb304fe9a76105aa |

## Verification status of every computer-assisted result (as of 14 Dec 2026)

Key to the column headings:
- **AI** means a fresh-context audit by an AI system (Claude; Codex for some earlier assessments).
- **Person** means a human.
- No AI check is a human verification.

| Result | Original computation | Re-computed | Independent programs (AI-written) | Person |
|---|---|---|---|---|
| Thm 6.1, 6.2, Cor 6.3 (113 box files, 72 + 41 runs) | Author's programs; author checked the proof, code and certificates | 14 Dec, by AI: SHA-256 of all 113 files; exact check that each box file fills its starting box; re-certification of a stratified sample of 4,284 boxes (3,936 proved, 0 refuted, the rest unresolved or not handled) | Earlier AI audits re-proved the same statements with their own C++ programs | Outside spot check: 500 boxes re-proved by a person outside the project with their own program; their reports carried a Codex formatting marker, so AI assistance in that check cannot be excluded. **Runs UQ, K, N1 and the run near γ = 1 have AI re-checks only.** |
| Thm 9.23 (cover, 99.57% of the admissible volume) | Author's programs, first run checked by the author (74%) | Every box re-verified in MPFR by `cover_verify_mpfr.py`; 14 Dec, by AI: exact overlap and volume check and re-certification of 1,346 boxes (all pass) | Checkers written in AI audits | None beyond the author's check of the first run |
| Cor 9.12 | Author's `mid_H_interval.py`, checked by the author | 14 Dec: corrected and re-run by AI (above) | Independent re-certification (`t4_certs.py`, AI audit P9a) covers (C3) and (C5) with no gap | Author checked the original; **not the corrected version** |
| Thm 9.7(c)/(d) (`e1_interval.py`), Cor 9.5 (`negC_H_interval.py`) | Author's programs, checked by the author | Not re-run on 14 Dec | Re-certified in AI audit P9a (`t4_certs.py`) | Author |
| Assumption 10.2 in the worked example | 14 Dec, AI (`ghost_interval.py`) | Re-run in two AI audits; one used a separately written evaluator and a different window | Yes (AI only) | **None. Not checked by the author.** |
| Thm 10.3 (Lean 4) | Formal proof, conditional on Assumption 10.2 | Rebuilt 14 Dec with `lake build` (Lean v4.37.0-rc2, Mathlib e47bb54); axioms propext, Classical.choice, Quot.sound only | — | Author checked the statement of 10–11 Dec |

## Software versions

- The 14 Dec re-runs used Python 3.12.16, mpmath 1.4.1, sympy 1.14.0 and NumPy 2.5.4 (conda environment `sage`).
- The supplement records NumPy 2.5.5 for the sharp sweep (see `sharp/as_run/sweep.out`).
- The meet-check rerun of 2 Dec recorded NumPy 2.5.3 in its own log (`meet_check/sharp_sweep.out`), so the README's "NumPy 2.5.3" is correct; its margin log records only Python 3.12.14. The supplement (Section S8) now lists the version of each rerun.
- Byte-identical output across NumPy 2.5.3 and 2.5.5 has been observed for the 45 sharp runs (same box-file SHA-256); it is not guaranteed in general. Each log records the version it was produced with, and that version is the one to rely on.
