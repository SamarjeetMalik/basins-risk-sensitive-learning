"""Mutation tests for the CURRENT check_supplement_v2.py.  Each test changes one formula, bound or check name and reruns the checker, which should fail.
Runs the checker unchanged first; it must pass.  A pattern that doesn't match exactly once counts as an error, not as a detection.
"rejected" means that the checker finished and reported a failure.  A crash is reported separately and counts as an error.
Two controls weaken true bounds, so the checker should pass.  They show that a pass is not evidence that a bound is sharp or that every error can be found.
Works in a temporary folder and changes nothing else.  Run: python -I -B mutation_tests.py [N]   (N = draws per group, default 400)"""
import os, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); N = sys.argv[1] if len(sys.argv) > 1 else '400'
src = open(os.path.join(H, 'check_supplement_v2.py')).read(); names = open(os.path.join(H, 'check_names.txt')).read()
M = [
 ('S3(a): wrong coefficient of rho', 'g*(1 + r - e), True)', 'g*(1 + 2*r - e) + g, True)'),
 ('S3(c): bound too large', 'g*(1 + g)/3, True)', 'g*(1 + g), True)'),
 ('S4: wrong identity (an error fixed earlier)', 'x*by**2 + y*bx**2)', 'x*by**2 - y*bx**2)'),
 ('S4: beta_* with a wrong sign', '- k*e/(bx + by + r/e)', '+ k*e/(bx + by + r/e)'),
 ('S4: e_B term with the wrong sign', '- r - t*r*eB', '- r + t*r*eB'),
 ('S4: Lambda_1 threshold too large', "Lb[0], mpf('.26'), True)", "Lb[0], mpf('.9'), True)"),
 ('S5: wrong sign in the expansion of Phi_1', 'X2 = f0*((2*e - 1 - r)*Pk[0]**-k - (1 + r)*Pk[2]**-k)', 'X2 = f0*((2*e - 1 - r)*Pk[0]**-k - (1 - r)*Pk[2]**-k)'),
 ('S5: kappa-eta units, wrong p_2', 'w*s*s + s*u + k*u*u, w*s*s + k*u*u\n', 'w*s*s + 2*s*u + k*u*u, w*s*s + k*u*u\n'),
 ('S2: X formula, wrong exponent', 'a*q**(-1 - m.k)*(m.k*v + m.g*c*q)', 'a*q**(-m.k)*(m.k*v + m.g*c*q)'),
 ('S2: F(0) wrong', 'm.F(mpf(0)), 1 - t*e)', 'm.F(mpf(0)), 1 - e)'),
 ('S2: (nsum) wrong', "eq('(nsum)', b, s*L + d", "eq('(nsum)', b, L + d"),
 ('not a number in a check', "ge('Q1 <= 1', mpf(1), q[0])", "ge('Q1 <= 1', mpf('nan'), q[0])"),
 ('a required check never runs', "if x*y < .25: ge('terms (b) second'", "if x*y < -1: ge('terms (b) second'"),
 ('a check that is not on the list', "ge('Q1 <= 1'", "ge('Q1 <= 1 renamed'"),
]
CONTROL = [
 ('S3(c): weaker but true bound', 'g*(1 + g)/3, True)', 'g/4, True)'),
 ('S4: weaker but true threshold', "Lb[1], mpf('1.3'), True)", "Lb[1], mpf('1.2'), True)"),
]
def run(text):
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, 'check_supplement_v2.py'), 'w').write(text); open(os.path.join(d, 'check_names.txt'), 'w').write(names)
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(d, 'check_supplement_v2.py'), N], capture_output=True, text=True)
    last = [l for l in r.stdout.split('\n') if l.startswith('expected checks')]
    return ('accepted' if r.returncode == 0 else 'rejected') if last else 'CRASHED'
bad = 0
def test(name, text, want):
    global bad
    got = run(text); bad += got != want; print('%-8s %-9s %s' % ('ok' if got == want else 'PROBLEM', got, name), flush=True)
test('checker unchanged', src, 'accepted')
for want, L in (('rejected', M), ('accepted', CONTROL)):
    for name, a, b in L:
        c = src.count(a)
        if c != 1: bad += 1; print('PROBLEM  pattern matches %d times: %s' % (c, name)); continue
        test(('control: ' if want == 'accepted' else '') + name, src.replace(a, b), want)
print('%d mutations, %d controls, N = %s, problems: %d' % (len(M), len(CONTROL), N, bad)); sys.exit(1 if bad else 0)
