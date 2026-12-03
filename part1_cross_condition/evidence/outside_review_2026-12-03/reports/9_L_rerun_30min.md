# Report 9: the nine L boxes with a 30-minute limit (received 3 December 2026)

Copied as received, through the author.

---

The nine L boxes were rerun with the unchanged round-3 monotonicity/corner-bound method, depth 60, and a 1,800-second per-box limit, using eight parallel workers.

All nine remained unresolved; none was refuted.

| Box | Status | Sub-boxes processed | Max depth | Stop reason |
|---|---|---:|---:|---|
| L1-1 | Unresolved | 10,377,650 | 53 | Time |
| L1-2 | Unresolved | 8,085,533 | 60 | Depth |
| L1-3 | Unresolved | 10,369,237 | 38 | Time |
| L1-4 | Unresolved | 10,436,141 | 36 | Time |
| L1-5 | Unresolved | 10,375,054 | 36 | Time |
| L2-1 | Unresolved | 10,403,983 | 58 | Time |
| L2-2 | Unresolved | 10,381,483 | 45 | Time |
| L2-3 | Unresolved | 10,391,886 | 56 | Time |
| L2-4 | Unresolved | 15,202,997 | 47 | Time |

For every box, the smallest frontier lower bound was non-finite (`−∞`) because the interval evaluator could not establish a positive lower endpoint for \(Q_1\) on the widest remaining sub-box. The corresponding frontier sub-boxes were:

- L1-1: `(γ,τ,e,ℓ,s,w,c)`  
  `lo=[0.1175,0,0,0.4,0.5625,0,0]`  
  `hi=[0.235,0.25,0.5,0.5,0.625,1,1]`

- L1-2:  
  `lo=[0.3525,0,0.875,0.6,0.875,0,0]`  
  `hi=[0.47,0.25,1,0.8,0.9375,0.5,1]`

- L1-3:  
  `lo=[0.05875,0,0.75,0.2,0.9375,0,0]`  
  `hi=[0.1175,0.25,0.875,0.3,0.96875,0.5,1]`

- L1-4:  
  `lo=[0.05875,0,0.5,0.2,0.78125,0,0]`  
  `hi=[0.1175,0.125,0.75,0.25,0.8125,0.5,1]`

- L1-5:  
  `lo=[0.1175,0,0.875,0.3,0.96875,0,0]`  
  `hi=[0.235,0.125,0.9375,0.4,0.984375,0.5,1]`

- L2-1:  
  `lo=[0.235,0,0,0.4,0.75,0,0]`  
  `hi=[0.47,0.25,0.5,0.6,0.875,1,1]`

- L2-2:  
  `lo=[0,0,0.5,0.6,0.5625,0,0.5]`  
  `hi=[0.1175,0.5,1,0.7,0.625,1,1]`

- L2-3:  
  `lo=[0.3525,0,0.5,0.3,0.625,0,0]`  
  `hi=[0.47,0.25,1,0.4,0.6875,1,1]`

- L2-4:  
  `lo=[0,0,0.5,0.5,0.625,0,0.5]`  
  `hi=[0.1175,0.5,1,0.6,0.6875,1,1]`

The unresolved frontier boxes cluster at the wide \(w=0\) and \(c=1\) boundaries, where \(s\,w\) can reach zero and direct interval powers become unusable. They do not specifically cluster near \(\ell=0\).

The optional H oversample was skipped.
