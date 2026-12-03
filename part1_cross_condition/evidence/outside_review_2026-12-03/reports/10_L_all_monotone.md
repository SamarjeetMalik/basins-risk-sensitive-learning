# Report 10: the nine L boxes with all three terms bounded at the largest Q_k (received 3 December 2026)

Copied as received, through the author, except that a local file path was removed.

---

The proposed L-run argument is valid. Since \(0\le e\le1\) and \(0.2\le\ell\le1\),

\[
\varrho_1=\ell^2(1-e^2)\ge0,\qquad
c_1=1+\ell^2-2e\ell\ge(1-\ell)^2\ge0.
\]

Thus all three \(Q_k\)-terms decrease with \(Q_k\), as confirmed from the paper’s formulas in [file citation; local path removed].

I reran the nine boxes using:

- upper \(Q_k\) bounds from the four \((x,y)\) corners;
- lower bounds for \(\varrho_k\) and \(c_k\);
- both endpoints of \(\tau\);
- the \(K\)-term dropped;
- depth limit 60.

All nine were proved immediately or after limited subdivision. No unresolved boxes or refutations remained.

| Box | Status | Sub-boxes processed | Greatest depth | Smallest terminal lower bound |
|---|---|---:|---:|---:|
| sh_L1-1 | Proved | 1 | 0 | 0.256159 |
| sh_L1-2 | Proved | 1 | 0 | 0.174555 |
| sh_L1-3 | Proved | 1 | 0 | 0.224389 |
| sh_L1-4 | Proved | 1 | 0 | 0.125841 |
| sh_L1-5 | Proved | 1 | 0 | 0.299374 |
| sh_L2-1 | Proved | 1 | 0 | 0.369399 |
| sh_L2-2 | Proved | 3 | 1 | 0.023615 |
| sh_L2-3 | Proved | 1 | 0 | 0.167305 |
| sh_L2-4 | Proved | 5 | 2 | 0.012075 |

For the two subdivided boxes, the initial parent lower bounds were negative (`−0.025919` and `−0.066067`), but every terminal child had a positive lower bound.

Final result: **9 proved, 0 unresolved, 0 refuted**.
