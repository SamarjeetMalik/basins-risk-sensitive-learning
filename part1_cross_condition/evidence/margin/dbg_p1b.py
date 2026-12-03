"""Where do the re-proofs of co_P1 boxes 6 and 3 stop?  Bisect as the checker does (14 cuts) and list why the final pieces fail."""
import sys, os, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np, cert_co as K
z = np.load(os.path.join(H, 'as_run_co/runs/co_P1_leaves.npz')); R = np.array(K.ROOTS['P1'], float); W = R[:, 1]-R[:, 0]
for i in (6, 3):
    st = [(z['lo'][i], z['hi'][i], 0)]; why = collections.Counter(); touch = 0; nf = 0; ex = None
    while st:
        l, h, d = st.pop()
        try: ok = K.prove('P1', l, h, 4); r = 'bound too low'
        except (ValueError, ZeroDivisionError) as e: ok = False; r = 'raised '+type(e).__name__+' '+str(e)
        if ok: continue
        if d >= 14:
            nf += 1; why[r] += 1
            # q1 = 0 is possible iff x y = 0, al be = 0 and e (al y + x be) = 0: here e = 0, x = 0 (l al >= 1) and be = z c = 0
            t = l[2] == 0 and l[6]*l[4] == 0 and h[3]*(h[4]+(4-h[4])*h[5]) >= 1; touch += t; ex = ex or (l.tolist(), h.tolist())
            continue
        j = int(np.argmax((h-l)/W)); m = .5*(l[j]+h[j]); h1 = h.copy(); h1[j] = m; l2 = l.copy(); l2[j] = m; st += [(l, h1, d+1), (l2, h, d+1)]
    print('box', i, 'failing pieces', nf, 'reasons', dict(why), '; of them can have q1 = 0 (e = 0, x = 0, be = 0):', touch, '\n   example', ex)
