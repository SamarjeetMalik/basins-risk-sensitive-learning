# Part 3: the figures of the paper and supplement

Programs and data that make the figures of the Nonlinearity manuscript and its supplement. Everything here is **numerical illustration or bookkeeping, not part of any proof**: the proofs rest on the certificates in parts 1 and 2.

## Layout
- `code/figures/`: the figure programs. `figures_basins.py` (schematic, cross, sharing, examples), `figures_new.py` (negC, delay, cover, delay_conv), `figures_extra.py` (regimes, depgraph, delaymap, uncert, plus the extra art/GIF/voxel renders), with the shared model `model.py` and `sharing_branches.py`. The `.out` files are the console output of the runs that made the paper's figures.
- `code/figures/delay_maps.py`, `extract_cover_boxes.py`, `cover_grid.py`: make the data files in `logs/derived/`.
- `code/half_delay_ext.py`: makes `logs/half_delay_ext.log`, read by the delay-convergence figure.
- `logs/derived/*.npz`: the data behind the delay maps, the uncertified-set figures and the extra renders (about 19 MB), so that the figures can be redrawn without re-running the long computations.
- `logs/cover_volume_r*.log`, `logs/cover_refine_r*.log`: the volume shares and search times quoted in the coverage figure.
- Output goes to `manuscript/figs/` (paper figures) and `figures_extra/` (extra renders).

## Running
Python 3.12, NumPy, SciPy, Matplotlib, mpmath (versions are printed at the top of each `.out` file). From `code/figures/`, with plain `python -B` (not `-I`, because the scripts import their siblings):

    python -B figures_basins.py
    python -B figures_new.py fig_negC fig_delay fig_delay_conv
    python -B figures_extra.py fig_uncert fig_delaymap fig_regimes

Checked on 7 Dec 2026 from a fresh copy of this folder: these ten figures (cross, delay, delay_conv, delaymap, examples, negC, regimes, schematic, sharing, uncert) come out byte-identical to the PDFs in the submitted manuscript.

Two figures need the manuscript source as well, which is in the submission's source package rather than here: `figures_new.py fig_cover` checks a theorem number against the manuscript's `.aux` file, and `figures_extra.py fig_depgraph` reads the citations inside each proof of the `.tex` files. Both expect the layout `<root>/manuscript/`, `<root>/supplement/`, `<root>/manuscript_iop/` next to `code/` and `logs/`.

To remake the data files from scratch: `extract_cover_boxes.py` needs the certified box lists `logs/cover_run_main.json` and `logs/cover_refine_r1.json` ... `cover_refine_r5.json` (in the Zenodo archive, about 1 GB), then `cover_grid.py`; `delay_maps.py map|art|cut|movie` integrates the ODE on grids of starts (hours on 10 processes).

## Checks for the results added on 11 December 2026
These are numerical checks the manuscript quotes, not figure programs, and they are not part of any proof. The audits behind them are in `audits/additions_2026-12-11/`.
- `code/figures/sharing_pathorder.py` (Remark 7.5): two learning paths that cross when sharing grows. Output in `sharing_pathorder.out`. Needs SymPy and SciPy.
- `code/figures/worst_general_w.py 0.001` (Remark 10.5): the Prelec example. It compares the diagonal passage time with κ*. Output in `worst_general_w.out`.
- `code/figures/worst_general_w_2d.py` (Remark 10.5): the full 2D flow from 91 starts. Output in `worst_general_w_2d.out`.
- `code/figures/coop_exact/` (Lemma 5.3): random tests (`num.py`) and interval certificates (`cert.py`, with failing controls in `cert_check.py`). See its README.
