"""After the fix: (1) are the two boxes re-proved, (2) does the old checker's enclosure of x reach 0 on every piece it failed on?"""
import sys, os, importlib.util
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np, cert_co as K, check_margin_cert as Ck
sp = importlib.util.spec_from_file_location('old', os.path.join(H, 'superseded', 'cert_co_seed41.py')); O = importlib.util.module_from_spec(sp); sp.loader.exec_module(O)
z = np.load(os.path.join(H, 'as_run_co/runs/co_P1_leaves.npz')); R = np.array(K.ROOTS['P1'], float); W = R[:, 1]-R[:, 0]
for i in (6, 3):
    for d in (0, 2, 4, 8, 14): print('box', i, 'max cuts', d, 'fixed checker re-proves', Ck.check(('co', 'P1', z['lo'][i], z['hi'][i], 4, W), d))
    st = [(z['lo'][i], z['hi'][i], 0)]; n = zero = now = 0
    while st:
        l, h, d = st.pop()
        try: ok = O.prove('P1', l, h, 4)
        except (ValueError, ZeroDivisionError): ok = False
        if ok: continue
        if d >= 14:
            v = [K.V(a, b) for a, b in zip(l, h)]; al = v[4]+K.cl(4-v[4], 0, 9)*v[5]; x = K.cl(1-v[3]*al, 0, 1); n += 1; zero += x.a == 0 and l[2] == 0 and l[4]*l[6] == 0; now += K.prove('P1', l, h, 4); continue
        j = int(np.argmax((h-l)/W)); m = .5*(l[j]+h[j]); h1 = h.copy(); h1[j] = m; l2 = l.copy(); l2[j] = m; st += [(l, h1, d+1), (l2, h, d+1)]
    print('box', i, 'old failing pieces', n, '; enclosures of x, e and be all reach 0:', zero, '; re-proved at once by the fixed checker:', now, flush=True)
