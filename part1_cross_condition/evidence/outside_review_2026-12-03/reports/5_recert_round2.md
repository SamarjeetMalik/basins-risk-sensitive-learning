The enhanced run completed using independent Arb interval arithmetic, fixed seed `20261203`, smear bisection, depth 24, and a 60-second limit per box. Eight workers ran boxes independently.

The original 129 proofs and newly proved boxes are separated below.

| Run | Proved earlier | Newly proved | Still unresolved | Refuted |
|---|---:|---:|---:|---:|
| hi_B1_00 | 9 | 1 | 0 | 0 |
| hi_B1_01 | 9 | 0 | 1 | 0 |
| hi_B1_02 | 8 | 2 | 0 | 0 |
| hi_B1_03 | 8 | 0 | 2 | 0 |
| hi_B1_04 | 7 | 3 | 0 | 0 |
| hi_B1_05 | 5 | 5 | 0 | 0 |
| hi_B1_06 | 2 | 8 | 0 | 0 |
| hi_B1_07 | 3 | 7 | 0 | 0 |
| hi_B1_08 | 3 | 7 | 0 | 0 |
| hi_B1_09 | 4 | 6 | 0 | 0 |
| hi_B1_10 | 0 | 10 | 0 | 0 |
| hi_B2_00 | 10 | 0 | 0 | 0 |
| hi_B2_01 | 9 | 1 | 0 | 0 |
| hi_B2_02 | 9 | 0 | 1 | 0 |
| hi_B2_03 | 8 | 2 | 0 | 0 |
| hi_B2_04 | 7 | 3 | 0 | 0 |
| hi_B2_05 | 7 | 3 | 0 | 0 |
| hi_B2_06 | 6 | 4 | 0 | 0 |
| hi_B2_07 | 4 | 5 | 1 | 0 |
| hi_B2_08 | 5 | 5 | 0 | 0 |
| hi_B2_09 | 1 | 8 | 1 | 0 |
| hi_B2_10 | 5 | 5 | 0 | 0 |
| **Total** | **129** | **85** | **6** | **0** |

Thus, **214 boxes are now interval-proved**, with **6 still unresolved** and **no refutations**.

For the six unresolved boxes, coordinates are ordered `(γ, τ, η, ω, s, w, c)`.

1. `hi_B1_01`, index `507487`

   `lo = [0.55, 0.25, 0.325, 0.0, 0.875, 0.9375, 0.9375]`

   `hi = [0.575, 0.5, 0.353125, 0.03125, 0.8828125, 1.0, 0.96875]`

   Best interval lower bound: `−9.375743994107223`

   Point-check minimum: `1.9295975891574757111`

   Dominant split coordinate: `γ` (24 splits)

2. `hi_B1_03`, index `960`

   `lo = [0.65, 0.25, 0.8875, 0.0, 0.375, 0.5, 0.5]`

   `hi = [0.7, 0.5, 0.94375, 0.125, 0.4375, 1.0, 0.75]`

   Best interval lower bound: `−4.442124044576322`

   Point-check minimum: `0.8490463908674370439`

   Dominant split coordinate: `γ` (24 splits)

3. `hi_B1_03`, index `667370`

   `lo = [0.65, 0.375, 0.49375, 0.0, 0.9140625, 0.984375, 0.9375]`

   `hi = [0.675, 0.5, 0.5218750000000001, 0.0078125, 0.91796875, 1.0, 0.953125]`

   Best interval lower bound: `−1.9989899582047186`

   Point-check minimum: `1.0133977137495060821`

   Dominant split coordinate: `γ` (24 splits)

4. `hi_B2_02`, index `579635`

   `lo = [0.625, 0.375, 0.49375, 0.0, 0.953125, 0.875, 0.90625]`

   `hi = [0.65, 0.5, 0.55, 0.0078125, 0.9609375, 0.90625, 0.9375]`

   Best interval lower bound: `−2.4385219867954016`

   Point-check minimum: `1.2284405770206770814`

   Dominant split coordinate: `γ` (24 splits)

5. `hi_B2_07`, index `788`

   `lo = [0.875, 0.25, 0.775, 0.125, 0.6875, 0.5, 0.75]`

   `hi = [0.9, 0.5, 0.8875, 0.25, 0.75, 1.0, 1.0]`

   Best interval lower bound: non-finite (`−∞` from the Arb enclosure)

   Point-check minimum: `0.7989329788241497125`

   Dominant split coordinate: `γ` (24 splits)

6. `hi_B2_09`, index `831597`

   `lo = [0.933125, 0.46875, 0.23359375000000004, 0.0, 0.9921875, 0.9990234375, 0.99853515625]`

   `hi = [0.935, 0.5, 0.24062500000000003, 0.00048828125, 0.992431640625, 0.99951171875, 0.9990234375]`

   Best interval lower bound: `−0.8135003152794009`

   Point-check minimum: `0.2369586323087394446`

   Dominant split coordinate: `γ` (24 splits)

Each point check used 1,000 random points, all 1,000 having `C > 0`, evaluated at 100-digit precision. The point checks found no counterexample, but they are not proofs.

I did not apply the optional centred/automatic-differentiation form. Therefore the final six remain genuinely interval-unresolved, not refuted.
