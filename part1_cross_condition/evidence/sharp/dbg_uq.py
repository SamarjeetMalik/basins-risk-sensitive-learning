"""UQ boxes that check_sharp_cert.py (seed 51) could not re-prove: exact psi, psi', psi'' (50 digits), the verifier's enclosures and the checker's."""
import sys, os, collections
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H_, os.path.join(H_, '..', 'margin')]
import numpy as np, verify_sh as L, cert_sh as K, check_sharp_cert as Ck
from check_sharp import psi
from formulas_co import M_, mp
from mpmath import iv
mp.mp.dps = 50; rng = np.random.default_rng(0)
z = np.load(os.path.join(H_, 'as_run/runs/sh_UQ_leaves.npz')); lo, hi, code = z['lo'], z['hi'], z['code']; R = np.array(K.ROOTS['UQ'], float); W = R[:, 1]-R[:, 0]
def exact(p):
    g, t, e, l, r = [M_(float(v)) for v in p]; h = M_('1e-12'); a, b, c = psi(g, t, e, l, r-h), psi(g, t, e, l, r), psi(g, t, e, l, r+h); return b, (c-a)/(2*h), (c-2*b+a)/h**2
def jets(l0, h0, ratio):
    """checker's jets: returns (low, upp) for psi, psi', psi''; ratio=True computes (q/a)^(1+k) from the ratio's log-derivatives"""
    v = [K.V(a, b) for a, b in zip(l0, h0)]; g, tau, e, l, r = v; k = 1-g; P = K.cl(1-2*g, 0, 1); el = e*l; o = K.cl(1-el, 0, 1); zero, two = iv.mpf(0), iv.mpf(2); r2 = K.sq(r); jm = K.jm
    a, b, q = (r2+2*e*r+1, 2*(r+e), two), (r2+1, 2*r, two), (r2+e*r+1, 2*r+e, two); w = (1+l*r, l, zero)
    na = tuple(2*k*(K.sq(e)-1)*x+P*o*y for x, y in zip(w, a)); nb = tuple(2*k*x-P*y for x, y in zip(w, b)); V1 = r+e-l
    nq = (k*V1*(e+2*r)-q[0], k*(e+2*r+2*V1)-q[1], 4*k-2)
    if ratio:
        def jr(N, D):
            R0 = N[0]/D[0]; L1 = N[1]/N[0]-D[1]/D[0]; L2 = N[2]/N[0]-K.sq(N[1]/N[0])-(D[2]/D[0]-K.sq(D[1]/D[0])); y = K.pw(R0, 1+k); pl = (1+k)*L1; return y, y*pl, y*(K.sq(pl)+(1+k)*L2)
        Ta, Tb = jm(jr(q, a), na), jm(jr(q, b), nb)
    else: h = K.jp(q, 1+k); Ta, Tb = jm(jm(h, K.jp(a, -1-k)), na), jm(jm(h, K.jp(b, -1-k)), nb)
    J = [x-y for x, y in zip(Ta, Tb)]
    return [float(K.affine(tau, (-J[i]).a, (-nq[i]).a)) for i in range(3)], [float(-K.affine(tau, J[i].a, nq[i].a)) for i in range(3)]
for i in (162155, 112264, 89754, 113301, 64005, 65132):
    l0, h0 = lo[i], hi[i]; c, b, d = L.evaluate('UQ', l0[None], h0[None]); pts = []
    for j in range(300):
        q = rng.random(5); q = np.where(rng.random(5) < .4, np.round(q), q); pts.append([float(v) for v in exact(l0+(h0-l0)*q)])
    pts = np.array(pts); badpts = ((pts[:, 0] < 0) & (np.abs(pts[:, 1]) < 1e-9) & (pts[:, 2] >= 0)).sum()
    print(f'box {i} code {code[i]} (rerun {c[0]}) lo {np.round(l0, 5).tolist()} hi {np.round(h0, 5).tolist()}')
    print('   exact ranges: psi [%.4g, %.4g]  psi\' [%.4g, %.4g]  psi\'\' [%.4g, %.4g]; bad points %d; verifier bound %.4g' % (*pts[:, 0][[pts[:, 0].argmin(), pts[:, 0].argmax()]], pts[:, 1].min(), pts[:, 1].max(), pts[:, 2].min(), pts[:, 2].max(), badpts, b[0]))
    for nm, f in (('checker (powers apart)', False), ('checker (ratio)', True)):
        a1, a2 = jets(l0, h0, f); print('   ', nm, 'psi\' in [%.4g, %.4g], psi\'\' in [%.4g, %.4g]; containing the exact values: %s' % (a1[1], a2[1], a1[2], a2[2], all(a1[m] <= pts[:, m].min()+1e-9 and a2[m] >= pts[:, m].max()-1e-9 for m in range(3))))
    print('    re-proved with max cuts', {d_: Ck.check(('sh', 'UQ', l0, h0, 3, W), d_) for d_ in (14, 18)}, flush=True)
