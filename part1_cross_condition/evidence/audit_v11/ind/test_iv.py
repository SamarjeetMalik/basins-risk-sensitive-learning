import sys, math
from fractions import Fraction as Fr
from mpmath import mp, mpf
mp.dps = 60
L1, L2l, L2h = float.fromhex('0x1.62e42fefp-1'), float.fromhex('0x1.473de6af278ecp-34'), float.fromhex('0x1.473de6af278eep-34')
print('ln2 split ok', mpf(L1)+mpf(L2l) < mp.log(2) < mpf(L1)+mpf(L2h), 'L1 bits', Fr(L1).numerator.bit_length(), 'remainders', mpf('.75')**19/mp.factorial(19)*mp.exp('.75') < mpf('1e-18'), mp.log(mpf('1e-290')) < -667, mp.log(mpf('1e285')) > 656, mp.exp(-690) < mpf('1e-299'), mp.exp(660) > mpf('1e286'))
n = dict(E=0, L=0, A=0, P=0); bad = dict(n); w = dict(E=mpf(0), L=mpf(0))
for ln in sys.stdin:
    t, *v = ln.split(); v = [float.fromhex(q) for q in v]; n[t] += 1
    if t in 'EL':
        x, l, h = v; y = mp.exp(mpf(x)) if t == 'E' else mp.log(mpf(x))
        if not (mpf(l) <= y <= mpf(h)): bad[t] += 1; print('BAD', t, x, l, h)
        elif math.isfinite(h) and abs(x) < 600 and l > 1e-250: w[t] = max(w[t], (mpf(h)-mpf(l))/(abs(y) if t == 'E' else max(abs(y), 1)))
    elif t == 'A':
        a, b = Fr(v[0]), Fr(v[1])
        F = [a+b, a-b, a*b, a/b if b else None, a*a]
        for i, f in enumerate(F):
            l, h = v[2+2*i], v[3+2*i]
            if i == 3 and (l == -math.inf): continue
            if not (Fr(l) <= f <= Fr(h)): bad[t] += 1
    else:
        y = mpf(v[0])**mpf(v[1])
        if not (mpf(v[2]) <= y <= mpf(v[3])): bad[t] += 1; print('BADP', v)
print(n, 'violations', bad, 'widest relative (exp), absolute-or-relative (log)', {k: mp.nstr(q, 3) for k, q in w.items()})
