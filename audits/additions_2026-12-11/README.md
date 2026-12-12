# Audits of the additions of 11 December 2026

Four fresh-context audits by separate AI sessions (Claude Opus 5.5). Each was given the manuscript text and a claimed result, but not the reasoning that produced it. Each re-derived the result and wrote its own scripts. These results were found with AI assistance (Claude Fable 5.2) after the author's checks of 10–11 December. The author has **not yet** checked them; Table 3 of the manuscript says so.

| Folder | Manuscript result | Verdict |
|---|---|---|
| `A/` | Lemma 7.3, Theorem 7.4 and Remark 7.5: more sharing never shrinks the basin of (1,1); paths can cross | correct with fixes (all minor); the fixes were made in the text |
| `B/` | Lemma 5.1 for C ≤ 0, and the case ρ = η of Corollary 9.6 (items B1 and B2) | correct. Item B3 (C = 0 with τη² > ρ) is conditional and is **not** in the manuscript |
| `C1/` | Remark 10.5: Theorem 10.3 for other weighting functions | correct with fixes to the statement; made in the text. Item C1′ (other unfolding parameters) has a gap and is **not** claimed |
| `D/` | Lemma 5.3: X > 0 on the square if and only if Ξ > 0 | correct with fixes (scope: it sharpens Lemma 5.2 only, not the proofs behind Table 2) |

**Numbering.** The audits use the numbering of the manuscript before these additions. Since then:

| Old number | New number |
|---|---|
| Example 5.3 | Example 5.4 |
| Lemma 5.4 | Lemma 5.5 |
| Theorem 5.5 | Theorem 5.6 |
| Theorem 10.5 | Theorem 10.6 |
| Lemma 10.6 | Lemma 10.7 |
| Theorem 10.7 | Theorem 10.8 |

All other numbers they cite are unchanged.

**Write-ups.** The write-ups that the audits refer to (`REPORT.md`) are not included; the manuscript contains the final proofs.

**Copied models.** `model.py` and `model_copy.py` are copies of `part3_figures/code/figures/model.py`.

**Scripts the manuscript cites.** These are in `part3_figures/code/figures/`:
- `sharing_pathorder.py` (Remark 7.5)
- `worst_general_w.py` and `worst_general_w_2d.py` (Remark 10.5)
- `coop_exact/` (Lemma 5.3)

Each has its output saved beside it.
