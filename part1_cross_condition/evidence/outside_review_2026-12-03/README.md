# Outside review, 3 December 2026

**What this is.** An outside reviewer received this package (all 13 ZIPs) and reported back through the author. Their reports are in `reports/`, copied as they were received, except that a local file path was removed from reports 4, 6, 7 and 10. **The reviewer is a person outside the project who wrote and ran their own program (as reported by the author; their name is not given here). That code is not included, because we don't have it.** `requests/MESSAGES_SENT.md` summarises what they were asked.

## Results
| Check | Scope | Result | Report |
|---|---|---|---|
| ZIP 1 received | SHA-256, listing | pass; 1,001 entries, manifest of 1,035 | 1 |
| Box files well formed | all 113 (`lo`, `hi`, `code`, shapes, no NaN or infinity) | pass | 2, 3 |
| Box files match `BOX_FILES_SHA256.txt` | all 113 | 113 match, 0 differ, 0 missing | 3 |
| Formulas used to re-check | main paper eqs. (2.1), (2.6), (5.1) | match the paper, as read by the reviewer | 4 |
| **Sample re-certification**, own code (Arb via `python-flint`), none of ours | code-4 boxes of the 22 `hi_B1_*`/`hi_B2_*` runs (Theorem 6.1, gamma >= 1/2), 10 per run, seed `20261203`: 220 of 15,416,119 such boxes | 2 s, depth 14: 129 proved. 60 s, depth 24, smear bisection: 85 more. Rewritten form (below): the last 6. **220 proved, 0 unresolved, 0 refuted** | 4, 5, 6 |
| **Sample re-certification of the bound 0.23** (gamma < 1/2), same kind of code, finite K form | code-4 boxes of the 26 `sh_H*` runs and `sh_L1`, `sh_L2`, 10 per run, seed `20261204`: 280 of 164,356,649 such boxes (2,541 of them in the L runs) | Depth 24, 60 s: **H runs 260 of 260 proved; L runs 11 of 20 proved, 9 unresolved; 0 refuted**. Retry of the 9 with the two shortcuts below, depth 40, 60 s: still 9 unresolved. Depth 60, 30 min each: still 9 unresolved. With all three terms bounded at the largest Q_k: the 9 proved. **280 proved, 0 unresolved, 0 refuted** | 7, 8, 9, 10 |

The 6 boxes left open after report 5 are listed there; report 6 proves them.

In the H runs the sample includes the smallest gamma, where our point checks found X/gamma only about 0.0025 above 0.23. The 9 unresolved L boxes are very wide (w and c span most of [0, 1]). For the retry (report 8) the reviewer first checked two shortcuts against the paper: for k = 2, 3 the term of X/gamma decreases in Q_k, so only the upper end of Q_k is needed, and each Q_k is affine in x and in y, so its extremes over a rectangle are at the corners. With both, at depth 40 and 60 s per box, the 9 stayed unresolved and none was refuted. (The reviewer reports "positive best lower bounds during subdivision"; that does not mean every sub-box was proved.) Their corrected point checks in them found X/gamma - 0.23 between about 1.08 and 2.18. **Report 7's point values for these boxes are superseded:** report 8 says that the routine behind them had an ordering error in the derivatives of Q_1, Q_2, Q_3 (its interval results were not affected). Report 7 is kept as received. With depth 60 and 30 minutes per box (report 9), all 9 were still unresolved, none refuted. In every box the frontier lower bound was -infinity, because the method needed the smallest value of Q_1, which reaches 0 where w = 0 and c = 1.

**How the 9 were closed (report 10).** In the L runs rho = l^2 and eta = e l with 0 <= e <= 1 and 0.2 <= l <= 1, so varrho_1 = l^2 (1 - e^2) >= 0 and c_1 = 1 + l^2 - 2 e l >= (1 - l)^2 >= 0. So the k = 1 term also decreases in Q_1, and all three terms can be bounded at the largest Q_k (from the four corners), with the smallest varrho_k and c_k, both ends of tau, and the K term (never negative) dropped. The reviewer checked this against the paper and proved all 9: seven with no subdivision, the other two after 3 and 5 sub-boxes. Their smallest terminal lower bounds were 0.012 to 0.369. This argument uses e <= 1, so it holds in the L runs only; the H runs did not need it. Before that, our own diagnostic (`our_frontier_check/`, mpmath interval arithmetic with the largest Q_k taken in floating point, Python 3.12.14, mpmath 1.4.1) had closed the 9 frontier sub-boxes of report 9 this way, and its bounds were below 200,000 random point values in each; it is **not a certificate and not part of the outside check**.

The optional low-gamma oversample was never run (reports 8 and 9).

## Why 6 boxes needed a rewritten formula
Five of the six have omega = 0 on an edge, so rho = 0 there. C = R_tau(s) contains rho^(-gamma), so its enclosure is infinite, although only C rho^gamma enters X, and that is finite. `requests/MESSAGES_SENT.md` (part D) gives the rewritten form. The reviewer checked this substitution against the paper and, with their own code and this form, proved all six (report 6: 245 to 6,668 sub-boxes each). Before that, our own program (`our_six_box_check/six.py`, mpmath interval arithmetic, Python 3.12.14, mpmath 1.4.1) had also proved them (`six.out`); that is our code, written by an AI, **not part of the outside check**.

## What this doesn't show
- It is a **spot check of 500 boxes of two kinds**, not a re-proof. It doesn't check the other codes (no candidate, empty, the cooperative bound, the uniqueness test, the hand test), the sharp charts P, Q, T1, T2, SR, SZ and UQ, whether the boxes fill their starting boxes, or the near-one run.
- A clean sample can't rule out a small rate of bad boxes: with 220 of 220 proved, a rate of about 1.4% would still be consistent with the sample at 95% confidence, and with 280 of 280 (bound 0.23), about 1.1%.
- The reviewer's checks of the files and of the formulas are their own statements; their code isn't available to us.

Supplement Section S8 ("The computations", paragraph "An outside spot check", pp. 20-21) describes this check and states that it was done by a person outside the project. (An earlier draft carried a red note asking who did the check; it has been resolved.)
