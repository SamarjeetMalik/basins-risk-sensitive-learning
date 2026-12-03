# Runs the authors' make_*.py texts with reads redirected to the real tree and writes captured in memory; compares with the frozen programs.
import os, io, builtins
E = '/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/'; real = open
for mk, outs in (('make_hi.py', {'verify_hi.py': 'as_run/margin/verify_hi.py'}), ('make_lo.py', {'verify_lo.py': 'as_run/margin/verify_lo.py', 'fuzz_hi.py': 'fuzz_hi.py', 'fuzz_lo.py': 'fuzz_lo.py'}), ('make_co.py', {'verify_co.py': 'as_run_co/margin/verify_co.py'})):
    cap = {}
    class W(io.StringIO):
        def __init__(s, n): super().__init__(); s.n = n; cap[n] = s
        def close(s): pass
    def o(f, m='r', *a, **k): return W(f) if 'w' in m else real(os.path.normpath(os.path.join(E, f)), m, *a, **k)
    ns = dict(open=o, __name__='__main__', __file__=E+mk); exec(compile(real(E+mk).read(), mk, 'exec'), ns)
    for n, w in cap.items(): t = outs.get(os.path.basename(n)); print(mk, '->', n, 'identical to', t, w.getvalue() == real(E+t).read() if t else None)
# constants and thresholds, exact
from fractions import Fraction as F
import math
e0, e1, g1, U, gb = map(F, (0.1, 0.08, 0.12, 6.4, 0.95)); D, l0, g2, E0 = map(F, (1.3, 0.74, 0.0345, 3.163))
print('E0^2 > 1/e0', E0**2 > 1/e0, ' E0^2 > 10.001', E0**2 > F('10.001'), ' g2 > 1/29', g2 > F(1, 29), ' l0^2 > 1/2+1/29', l0**2 > F(1, 2)+F(1, 29), ' D l0 < 1', D*l0 < 1, ' 0.143 > 1/7', F(0.143) > F(1, 7))
print('far lo: g1(1-e1) - (1-g1)/2/U =', float(g1*(1-e1)-(1-g1)/2/U), '> 1/32', g1*(1-e1)-(1-g1)/2/U > F(1, 32), '; far hi worst kappa=1/2:', float(F(1, 2)*(1-e0)-F(1, 4)), '> 1/8', F(1, 2)*(1-e0)-F(1, 4) > F(1, 8), '; at gamma-bar', gb*(1-e0)-(1-gb)/2 > (1-gb)/4)
print('my far bounds: lo 1/8(1-5/64)-(7/8)/2/6 =', float(F(1, 8)*(1-F(5, 64))-F(7, 16)/6), F(1, 8)*(1-F(5, 64))-F(7, 16)/6 > F(1, 32), '; hi (kappa=1/2): 1/2*3/4-1/4/(5/4) =', float(F(3, 8)-F(1, 5)), '> 1/8; slope ok 3/4 - 1.4 kappa > 0:', F(3, 4)-F(7, 5)*F(1, 2) > 0)
print('my constants: 3.14^2 > 128/13', F(3.14)**2 > F(128, 13), '; 1.34*0.74 < 1', F(1.34)*F(0.74) < 1, '; 0.5722/0.4278 < 1.34', F(0.5722)/(1-F(0.5722)) < F(1.34), '; 1-0.95 double < 0.0509', 1-gb < F('0.0509'), '; 0.8572/0.1428 > 6', F(0.8572)/(1-F(0.8572)) > 6, '; b range K2: sqrt(1/8+0.15^2) < 0.42', F(1, 8)+F(9, 400) < F(0.42)**2, '; corner contains paper corner: 0.25/0.875 < 0.3', F(1, 4)/F(7, 8) < F(0.3))
print('gamma 2^(kappa/gamma) at 3/32 =', 3/32*2**((1-3/32)/(3/32)), '; code ln2 constant below ln2 by relative', (math.log(2)-0.6931471805)/math.log(2), '(covers the one unguarded rounding of (1-g)/g, 2^-52 relative)')
