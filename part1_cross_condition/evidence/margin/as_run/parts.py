"""All runs.  Only gamma is cut, at shared doubles, so the parts cover each case exactly.  HI: gamma in [1/2, 0.95], margin kappa/4.  LO: gamma in [0, 1/2], margin 1/32."""
GH = [0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9, 0.92, 0.935, 0.95]
GA = [0.0, 0.01, 0.02, 0.04, 0.08, 0.12]; GB = [0.12, 0.15, 0.2, 0.3, 0.4, 0.5]
def parts():
    P = [('hi', c, 'hi_'+c, None) for c in ('K', 'C1', 'C2')] + [('hi', c, f'hi_{c}_{i:02d}', (GH[i], GH[i+1])) for c in ('B1', 'B2') for i in range(len(GH)-1)]
    P += [('lo', c, 'lo_'+c, None) for c in ('N1', 'N2', 'N3', 'N4', 'N5', 'N6', 'C1', 'C2')]
    P += [('lo', c, f'lo_{c}_{i}', (GA[i], GA[i+1])) for c in ('A1', 'A2', 'A3') for i in range(len(GA)-1)]
    P += [('lo', c, f'lo_{c}_{i}', (GB[i], GB[i+1])) for c in ('B1', 'B2') for i in range(len(GB)-1)]
    return P
