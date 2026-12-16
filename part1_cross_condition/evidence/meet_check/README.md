# The meet() check (2 December 2026)

**Why.** The outside review of 2 December noted that `meet(a, b)` has no test for an empty result. This function intersects two enclosures of Q_1 and is used in all four Python verifiers. The two enclosures are algebraically identical forms of Q_1, so with correct outward rounding their intersection contains the true range. An empty intersection would therefore mean one enclosure is already wrong. This check asks whether that ever happened in the saved runs.

**What was done.** An AI made a copy of `margin/as_run` (58 runs, gamma >= 1/2 and others) and `sharp/as_run` (45 runs, the bound 0.23) and ran both sweeps again with their original commands. The only change was to `meet()` in the four verifier files (`patch.py`): it now also counts the boxes it sees, the empty results (lower end above upper end), the NaNs and the largest gap. The sweep drivers check the files against `SHA256SUMS`, so that list was regenerated for the patched copies (`*_SHA256SUMS_patched.txt`). The saved runs in this package were not touched.

**Result** (`SUMMARY.txt`, `*_sweep.out`, `meet_counts_*/`):

| Sweep | Runs certified | Boxes through meet() | Empty | NaN |
|---|---|---|---|---|
| `margin` | 58 of 58 | 433,019,949 | 0 | 0 |
| `sharp` | 45 of 45 | 3,315,949,949 | 0 | 0 |

**All 103 new box files have the same SHA-256 as the saved ones** in `BOX_FILES_SHA256.txt`. So these saved certificates reproduce byte for byte from the programs in this package.

**What this doesn't show.** It shows that no empty intersection occurred in these runs, not that the enclosures are correct. It ran on the same Apple ARM64 computer as the original runs (Python 3.12.14, NumPy 2.5.3, mpmath 1.4.1, as the first line of `sharp_sweep.out` records; `margin_sweep.out` records only Python 3.12.14). The original `sharp/as_run` sweep, earlier the same day, recorded NumPy 2.5.5, so the byte-identical box files were produced under two NumPy patch versions. It didn't instrument the C++ programs: audit v12's `meet()` (`audit_v12/ind/iv.hpp`) falls back to the first enclosure when the intersection is empty, and the gamma <= 0.95 program's (`margin/rerun_v11/iv.hpp`) has no test. It didn't cover `margin/as_run_co` (the 9 co runs, which no result uses) or the near-one run. A run on other hardware would be stronger evidence.

**To repeat it** (about 2 hours on 8 cores; Python with `numpy` and `mpmath`):
```
cp -R evidence/margin/as_run COPY/margin/as_run;  cp -R evidence/sharp/as_run COPY/sharp/as_run   # COPY is a new folder
# in each copy: empty runs/ (box files, if present), mkdir meet_counts
python3 -I -B evidence/meet_check/patch.py COPY/sharp/as_run/sharp/verify_lo.py COPY/sharp/as_run/sharp/verify_sh.py COPY/margin/as_run/margin/verify_lo.py COPY/margin/as_run/margin/verify_hi.py
# in each copy: regenerate SHA256SUMS from its own file list (compare with *_SHA256SUMS_patched.txt)
cd COPY/margin && python3 -I -B as_run/sweep.py 7 > as_run/sweep.out;  cd ../sharp && python3 -I -B as_run/sweep.py 8 > as_run/sweep.out
python3 -I -B evidence/meet_check/summarize.py COPY
```
`summarize.py` compares hashes, so it needs no saved box files. The first version of `patch.py` wrote the counts at exit using `__file__`, which no longer exists then; the version here records the path at start-up.
