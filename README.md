# Basins of attraction for risk-sensitive learners — code and certificates

Programs, logs and audit scripts behind the computer-assisted results of

> S. Malik, *Where does learning end? Basins of attraction for risk-sensitive learners when cooperativity fails* (manuscript, prepared for submission to *Nonlinearity*).

Theorem numbers below are those of the manuscript. The large certificate files (saved interval boxes) are too big for GitHub and are archived at Zenodo, [doi:10.5281/zenodo.24867346](https://doi.org/10.5281/zenodo.24867346) (this DOI resolves to the latest version), together with a copy of this repository; [`CERTIFICATES.md`](CERTIFICATES.md) lists each file with its SHA-256.

## What is here

| Folder | Paper results | Contents |
|---|---|---|
| `part1_cross_condition/` | Theorems 6.1 and 6.2, Corollary 6.3 (Section 6, supplement Sections S2–S10) | interval sweeps that produced the saved boxes (`evidence/margin`, `evidence/sharp`, `evidence/gap_to_one`), their logs and verdicts, box re-checkers, three independent C++ re-proofs (`evidence/audit_v8`, `audit_v11`, `audit_v12`), the `meet()` re-run, the outside spot check (`evidence/outside_review_2026-12-03`), and the numerical checks quoted in the paper (`paper_checks/`) |
| `part2_corners_and_delays/` | Sections 9 and 10: Corollaries 9.5 and 9.12, Theorem 9.7, Theorem 9.23 (the parameter-box cover), Proposition 9.18, and the numerical remarks, including the grid check of Assumption 10.2 in the worked example (`code/check_ghost_assumption.py`, output in `logs/check_ghost_assumption.out`; needs only mpmath) | `code/` and `logs/` (small logs only) |
| `lean_theorem_10_3/` | Theorem 10.3 | a Lean 4 proof of Theorem 10.3 (Lean v4.37.0-rc2, Mathlib pinned in `lake-manifest.json`); build with `lake exe cache get` and then `lake build` from that folder, and do not run `lake update`. The main statement is `BasinLean.theorem103AdmissiblePassageTimeSup_tendsto` in `BasinLean/Basic.lean`. It is conditional on Assumption 10.2 and assumes power weighting; see the paragraph after Theorem 10.3 in the paper |
| `part3_figures/` | The figures of the paper and supplement (numerical illustration, not proofs), with the data files they read; ten of the twelve redraw byte-identically from this folder alone (see its README) | `code/figures/`, `logs/derived/` |
| `audits/` | Sections 9–10 | fresh-context audit reports with their scripts, including a full re-proof of every box of the Theorem 9.23 cover by checkers that AI audits wrote separately from the text (`A_refine_passes_r1_r4/`) |

## Requirements

Python 3.12 (the runs used 3.12.16 for Sections 9–10 and 3.12.14 for Section 6), NumPy 2.5, mpmath 1.4, gmpy2 2.3 (MPFR). The C++ re-proofs in `part1_cross_condition/evidence/audit_v*/` need a C++17 compiler; see the README in each folder. Run Python from the folder that holds the script, because scripts use relative paths. For the Section 9–10 programs in `part2_corners_and_delays/code/`, use plain `python` (not `-I`): `-I` drops the script's folder from the import path, so scripts that import a sibling module (`cover_controls.py`, `cover_verify_mpfr_full.py`, anything importing `cover_mid` or `find_mp`) fail with `ModuleNotFoundError`. The Theorem 6.1 sweeps (`sweep.py`) add their own folder and work with `-I`. Note that `cover_volume.py` writes its first argument (the union file) and `cover_run.py`/`cover_refine*.py` write `../logs/cover_*_<tag>.json`; run them in a copy if you want to keep the archived files untouched.

## Reproducing the main certificates

**Theorem 9.23 (cover of a parameter box).** From `part2_corners_and_delays/code/`:

```bash
python cover_run.py 0.1 0.9 0.1 0.9 0.1 0.9 0.1 0.5 8 8 8 4 6 main   # first run over D: 2,048 root boxes, depth 6 -> logs/cover_run_main.json
python cover_refine.py ../logs/cover_run_main.json r1 3   # refinement passes r1-r3
python cover_refine.py ../logs/cover_refine_r1.json r2 2
python cover_refine.py ../logs/cover_refine_r2.json r3 2
python cover_refine4.py ../logs/cover_refine_r3.json r4 2 # pass 4: wider search for constants (cover_mid2.py)
python cover_verify_mpfr.py ../logs/cover_refine_r4.json  # proof-grade re-verification in MPFR (80 bits, directed rounding)
python cover_refine5.py ../logs/cover_refine_r4.json r5 2 # pass 5: sharper corner condition (Kc**) of Proposition 9.18 (cover_mid3.py)
python cover_verify_mpfr_full.py ../logs/cover_refine_r5.json  # MPFR re-verification, also checks (Kc**) boxes
python cover_controls.py ../logs/cover_refine_r4.json 200 1 # deliberate-error controls (seed 1): every perturbed box must fail
python cover_controls.py ../logs/cover_refine_r5.json 200 1 # same for the fifth pass (needs cover_refine_r5.json from Zenodo)
python cover_volume.py ../logs/cover_union_r5.json ../logs/cover_run_main.json ../logs/cover_refine_r{1,2,3,4,5}.json
```

Only the stored (box, constants) pairs matter for the proof: `cover_verify_mpfr.py` re-checks each against Lemma 9.22 independently of the search. The search programs (`cover_mid*.py`) use floating point and only *propose* constants. The certified box lists are on the archive (see `CERTIFICATES.md`); put them in `part2_corners_and_delays/logs/` before running the verifier.

**Theorem 6.1.** See `part1_cross_condition/evidence/*/README*` and the supplement. In short: `python -I -B as_run/sweep.py 8` from `evidence/sharp/` (45 runs, about 1.7 h on 8 processes) and `python -I -B as_run/sweep.py 7` from `evidence/margin/`; each run ends with a `VERDICT` line. Compare the produced box files with `part1_cross_condition/BOX_FILES_SHA256.txt`.

## Status of the evidence

Appendix B of the manuscript says how each result has been checked: its Table 5 lists what supports each result, and Section B.2 describes how AI tools were used and checked. [`CERTIFICATES.md`](CERTIFICATES.md) gives the status of each computer-assisted result. In brief:

- **The author** checked the proofs, the interval-arithmetic code and the certificates (3–4 December 2026, with later additions on 10–11 December). Table 5 lists the exceptions. Those that concern files here are:
  - the rounding correction of 14 December 2026 to the certificate of Corollary 9.12 (`mid_H_interval.py`); the author checked the original version;
  - the interval certificate of Assumption 10.2 in the worked example (`ghost_interval.py`);
  - the checks for the results added on 11 December 2026 (`part3_figures/`, `audits/additions_2026-12-11/`).

  These have AI checks only.
- **AI systems** (Claude, Anthropic; Codex, OpenAI) were used to develop code and proofs and to run fresh-context audits, whose reports and scripts are included. An AI audit is not a human verification, and errors shared by such systems could survive it.
- **The Lean proof** in `lean_theorem_10_3/` was written by GitHub Copilot. The author checked that its definitions and statements match the paper; its proofs were checked by Lean's kernel, not read by the author.
- **One outside spot check** by a person: 500 sampled Theorem 6.1 boxes re-proved with their own program (`part1_cross_condition/evidence/outside_review_2026-12-03/`). A spot check is not a re-proof. Every other independent check was done by an AI system.
- Apart from Theorem 10.3, nothing here has been formally verified.

Known caveats are recorded in the audit reports, among them: the interval library shared by the Section 6 sweeps has a faulty logarithm, which every verifier replaces at start-up (importing the library alone gives the faulty version); and some old logs do not record library versions.

## Redactions

Absolute paths of the computer the runs were made on were replaced by relative paths or by `<scratch>` in 11 text files (listed in `REDACTIONS.md`). No computation depends on them.

## Licence

Code, certificates and logs: MIT (see `LICENSE`), the same licence as the Zenodo record.
