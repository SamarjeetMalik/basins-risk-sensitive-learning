# Report 8: retry of the nine L boxes (received 3 December 2026)

Copied as received, through the author.

---

I checked both proposed arguments against the paper:

- For \(k=2,3\),

\[
f(Q)=(1-\gamma)\rho Q^{\gamma-2}+\gamma c_kQ^{\gamma-1}
\]

has

\[
f'(Q)
=(1-\gamma)\rho(\gamma-2)Q^{\gamma-3}
+\gamma c_k(\gamma-1)Q^{\gamma-2}<0
\]

for \(0<\gamma<1\), \(\rho>0\), and \(c_k>0\). Evaluating at the upper \(Q_k\) endpoint is therefore valid.

- Each \(Q_k\) is affine in \(x\) and \(y\) separately, so its extrema over an \((x,y)\) rectangle occur at the four corners. I used those corner bounds.

The nine L boxes were rerun with independently written outward-rounded Arb arithmetic, finite \(K\), the monotonic \(k=2,3\) bounds, corner-based \(Q_k\) intervals, depth 40, and a 60-second per-box limit.

| Run | Sampled | Proved | Unresolved | Refuted |
|---|---:|---:|---:|---:|
| sh_H1_00–sh_H1_12, each | 10 | 10 | 0 | 0 |
| sh_H2_00–sh_H2_12, each | 10 | 10 | 0 | 0 |
| sh_L1 | 10 | 5 | 5 | 0 |
| sh_L2 | 10 | 6 | 4 | 0 |
| **Total** | **280** | **271** | **9** | **0** |

The nine boxes remained interval-unresolved, despite positive best lower bounds during subdivision. Corrected high-precision point checks gave positive minima between approximately **1.08 and 2.18**; no point refutation was found.

One integrity note: the first sharp-run auxiliary point-check routine had an ordering error in the \(Q_1,Q_2,Q_3\) derivatives. I corrected it and recomputed these nine checks; the interval results were unaffected.

The optional 80-box H oversample was not completed because decompressing the very large sharp archives exceeded the available run window. No oversample result is being claimed.
