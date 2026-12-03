# What the reviewer was asked (3 December 2026)

These are the requests that the reports in `../reports/` answer, in order. The author pasted them to the reviewer; the first reply ("What would you like me to do with this draft...") is not saved, and only the answer to it is given here.

## A. After report 2 (ZIP 2 only)
Asked for: (1) the same structural check on ZIPs 3-13; (2) every `.npz` checked against `BOX_FILES_SHA256.txt`; (3) a plain statement of whether any boxes would be re-certified, and to keep four results apart: files intact, hashes match, boxes re-certified, proof correct. Report 3 answers this.

## B. Sample re-certification (answered by report 4)
- Runs: `evidence/margin/as_run/runs/hi_B1_00` ... `hi_B1_10` and `hi_B2_00` ... `hi_B2_10` (Theorem 6.1, gamma >= 1/2).
- Boxes: `code == 4`. Each claims X/gamma > (1-gamma)/4 at every point of the box where C > 0.
- Coordinates: each row of `lo`, `hi` is a closed box in (gamma, tau, eta, omega, s, w, c); rho = eta^2 omega; in `hi_B1_*` (x, y) = (s w, c), in `hi_B2_*` (x, y) = (c, s w); C = R_tau(s).
- Formulas: main paper eqs. (2.1), (2.6) and (5.1), with the instruction to check them against the paper rather than take them from the message.
- Method: own outward-rounded interval code; C bounded below by max(R_tau(s), 0); bisection; no code from this package (not the verifiers, not `cap/verify_p1.py`).
- Report per run: sampled, proved, not resolved, refuted (with box and point).
- A follow-up made clear that this was the task, not a draft to review, and that a point check, if used, must be labelled as not a proof.

## C. The unresolved boxes (answered by report 5)
Rerun only the 91 unresolved boxes of the same sample: about 60 s and depth 24 per box, bisection on the coordinate that most improves the lower bound ("smear"), optionally a centred form. Same claim. Report the remaining boxes with `lo`, `hi`, best lower bound, a 1,000-point high-precision point check, and the coordinate split most; keep the earlier and new proofs apart.

## D. The last six boxes (answered by report 6)
Five of the six remaining boxes have omega = 0 on an edge, so rho = 0 there and the enclosure of C = R_tau(s), which contains rho^(-gamma), is infinite. In X only C rho^gamma appears, and from (2.6) and (5.1):
K = C rho^gamma = -s^(1-2 gamma) sum_k a_k Q_k^(gamma-1) d_x Q_k at x = y = s, and X/gamma = gamma K (xy)^(gamma-1) + sum_k a_k Q_k^(gamma-2) [(1-gamma) varrho_k + gamma c_k Q_k], with K bounded below by max(inf K, 0).
The reviewer was asked to check this substitution against the paper, rerun the six boxes with it using its own code, and give a final total out of 220 by method.

## E. The sharp runs, bound 0.23 for gamma < 1/2 (answered by report 7)
- Runs: `evidence/sharp/as_run/runs/sh_H1_00` ... `sh_H1_12`, `sh_H2_00` ... `sh_H2_12` (gamma cut at 0.01, 0.03, 0.05, 0.08, 0.12, 0.16, 0.2, 0.25, 0.3, 0.35, 0.4, 0.44), `sh_L1`, `sh_L2`. Boxes with `code == 4`; each claims X/gamma > 0.23 wherever C > 0 (and gamma > 0).
- Coordinates (gamma, tau, a, b, s, w, c). H: (a, b) = (lambda, R), eta = lambda, rho = lambda^2 R. L: (a, b) = (e, l), eta = e l, rho = l^2. low = s w, high = s + (1-s) c; in `*1` runs (x, y) = (low, high), in `*2` runs (high, low). C = R_tau(s).
- Formula: the finite K form of part D; the term gamma K (xy)^(gamma-1) is never negative and may be dropped where it isn't finite.
- 10 boxes per run; optionally 20 more from each of `sh_H1_00`, `sh_H2_00`, `sh_H1_01`, `sh_H2_01`. Our point checks found X/gamma - 0.23 as small as about 0.0025 in the `_00` and `_01` runs, and the reviewer was told so.

## F. Retry of the 9 L boxes (answered by report 8)
Retry the 9 unresolved L boxes, with two suggestions to check against the paper first: for k = 2, 3 the term Q^(gamma-2)[(1-gamma) rho + gamma c_k Q] decreases in Q, so only the upper end of Q_k is needed; and each Q_k is affine in x and in y, so over a rectangle in (x, y) its extremes are at the corners. Also the optional low-gamma oversample. Report 8: the reviewer confirmed both suggestions, used them, and raised the depth to 40 with 60 s per box; the 9 boxes were still unresolved, none refuted. The oversample was not run.

## G. Longer rerun of the 9 L boxes (answered by report 9)
Rerun the same 9 L boxes with a much longer time limit (about 30 minutes per box), reporting for each box the result, the number of sub-boxes and the smallest lower bound reached. Report 9: still 9 unresolved, 0 refuted; frontier lower bound -infinity through inf Q_1.

## H. All three terms at the largest Q_k (answered by report 10)
In the L runs varrho_1 = l^2 (1 - e^2) >= 0 and c_1 >= (1 - l)^2 >= 0, so the k = 1 term also decreases in Q_1. Check this, then rerun the 9 with every term at the largest Q_k from the corners, the smallest varrho_k and c_k, both ends of tau, and the K term dropped. The reviewer was told that our own quick (non-certificate) check closed its 9 frontier sub-boxes this way, with lower bounds 0.36 to 1.40. Report 10: all 9 proved.
