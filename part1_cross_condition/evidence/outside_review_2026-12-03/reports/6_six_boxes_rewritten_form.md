The substitution is correct. From equation (2.6),

\[
C\rho^\gamma
=
-s^{1-2\gamma}\sum_k a_kQ_k^{\gamma-1}\partial_xQ_k
=:K.
\]

Substituting into equation (5.1), after dividing by \(\gamma\), gives exactly

\[
X/\gamma
=
\gamma K(xy)^{\gamma-1}
+
\sum_k a_kQ_k^{\gamma-2}
\big[(1-\gamma)\varrho_k+\gamma c_kQ_k\big].
\]

For \(\rho>0\), \(C>0\iff K>0\). The rewritten expression provides the finite continuous form at the \(\omega=0\) boundary. The equations were checked against `paper/main.pdf` [file citation; local path removed].

All six remaining boxes were proved using the rewritten form, outward-rounded Arb intervals, smear bisection, depth limit 24, and analytically tightened endpoint bounds for the nonnegative \(Q_k\) products.

| Box | Proved | Terminal sub-boxes | Maximum depth |
|---|---:|---:|---:|
| hi_B1_01, index 507487 | Yes | 938 | 14 |
| hi_B1_03, index 960 | Yes | 667 | 13 |
| hi_B1_03, index 667370 | Yes | 854 | 14 |
| hi_B2_02, index 579635 | Yes | 245 | 11 |
| hi_B2_07, index 788 | Yes | 6,668 | 17 |
| hi_B2_09, index 831597 | Yes | 1,177 | 15 |

Final fixed-sample totals:

| Method | Proved | Unresolved | Refuted |
|---|---:|---:|---:|
| Plain form, 2 s, depth 14 | 129 | 91 | 0 |
| Plain form, 60 s, depth 24, smear bisection | 85 newly proved | 6 | 0 |
| Rewritten \(K=C\rho^\gamma\) form | 6 newly proved | 0 | 0 |
| **Total sample** | **220** | **0** | **0** |

Thus the complete 220-box sample is now interval-proved independently, with no refutations.
