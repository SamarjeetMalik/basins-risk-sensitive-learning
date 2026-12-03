"""All runs: (program, case, name, gamma cut or None), margin 0.23.  Only gamma is cut, at shared doubles.
sh: verify_sh.py, gamma <= 0.47 (T1, T2: gamma <= 1/2).  lo: verify_lo.py (unchanged from margin/as_run), gamma in [0.47, 1/2], rho < tau eta^2."""
GH = [0.0, 0.01, 0.03, 0.05, 0.08, 0.12, 0.16, 0.2, 0.25, 0.3, 0.35, 0.4, 0.44, 0.47]; GB = [0.47, 0.48, 0.49, 0.5]
def parts():
    P = [('sh', c, 'sh_'+c, None) for c in ('T1', 'T2', 'SR', 'SZ', 'UQ', 'P1', 'P2', 'L1', 'L2', 'Q1', 'Q2')]
    P += [('sh', c, f'sh_{c}_{i:02d}', (GH[i], GH[i+1])) for c in ('H1', 'H2') for i in range(len(GH)-1)]
    P += [('lo', c, 'lo_'+c, (0.47, 0.5)) for c in ('C1', 'C2')] + [('lo', c, f'lo_{c}_{i}', (GB[i], GB[i+1])) for c in ('B1', 'B2') for i in range(len(GB)-1)]
    return P
