The independent sharp-run check is complete using the finite \(K=C\rho^\gamma\) form from `paper/main.pdf` [file citation; local path removed].

Method: separately written Arb interval checker, endpoint-tightened \(Q_k\) bounds, smear bisection, depth 24, 60 seconds per box. Seed: `20261204`. Sample: 10 code-4 boxes per run, 280 total. The optional 20-box low-\(\gamma\) oversample was not run.

| Run | Sampled | Proved | Unresolved | Refuted |
|---|---:|---:|---:|---:|
| sh_H1_00–sh_H1_12, each | 10 | 10 | 0 | 0 |
| sh_H2_00–sh_H2_12, each | 10 | 10 | 0 | 0 |
| sh_L1 | 10 | 5 | 5 | 0 |
| sh_L2 | 10 | 6 | 4 | 0 |
| **Total** | **280** | **271** | **9** | **0** |

All unresolved boxes had positive high-precision point checks; these are not proofs.

Coordinates are ordered `(γ, τ, a, b, s, w, c)`.

`sh_L1` unresolved boxes:

1. `lo=[0.1175,0,0,0.4,0.5625,0,0]`, `hi=[0.235,0.5,0.5,0.5,0.625,1,1]`  
   Interval lower: `−86.0865317550`; point check: `1.4160953255`.

2. `lo=[0.3525,0,0.875,0.6,0.875,0,0]`, `hi=[0.47,0.5,1,0.8,0.9375,0.5,1]`  
   Interval lower: `−95.4003577231`; point check: `1.1103413117`.

3. `lo=[0.05875,0,0.75,0.2,0.9375,0,0]`, `hi=[0.1175,0.5,0.875,0.3,0.96875,0.5,1]`  
   Interval lower: non-finite; point check: `2.1589712647`.

4. `lo=[0.05875,0,0.5,0.2,0.78125,0,0]`, `hi=[0.1175,0.25,0.75,0.25,0.8125,0.5,1]`  
   Interval lower: `−9.8680373671`; point check: `1.2859476417`.

5. `lo=[0.1175,0,0.875,0.3,0.96875,0,0]`, `hi=[0.235,0.25,0.9375,0.4,0.984375,0.5,1]`  
   Interval lower: `−95.1902562796`; point check: `1.8387519578`.

`sh_L2` unresolved boxes:

1. `lo=[0.235,0,0,0.4,0.75,0,0]`, `hi=[0.47,0.5,0.5,0.6,0.875,1,1]`  
   Interval lower: non-finite; point check: `2.1548399616` from 830 valid \(C>0\) points.

2. `lo=[0,0,0.5,0.6,0.5625,0,0.5]`, `hi=[0.235,0.5,1,0.7,0.625,1,1]`  
   Interval lower: `−484.6943116590`; point check: `2.4672095489`.

3. `lo=[0.3525,0,0.5,0.3,0.625,0,0]`, `hi=[0.47,0.5,1,0.4,0.6875,1,1]`  
   Interval lower: `−66.1831500443`; point check: `1.6342114162`.

4. `lo=[0,0,0.5,0.5,0.625,0,0.5]`, `hi=[0.235,0.5,1,0.6,0.6875,1,1]`  
   Interval lower: `−1462.6248245949`; point check: `2.5205452415`.

No refutations were found. This covers only the sampled code-4 boxes in the H/L runs; it does not check charts P, Q, T1, T2, SR, SZ, UQ, other certification codes, or region coverage.
