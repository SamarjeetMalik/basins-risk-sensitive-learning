"""Non-power weighting: one example for Theorem A (global cooperativity) and one for Theorem B
(cooperativity off a strip and two corners), the second with a separatrix that ends on the edge.

For each example the script checks the hypotheses on grids (and D near 0 in 60-digit arithmetic),
traces the saddle's stable manifold backward, and compares a 20x20 grid of simulated starts with
the side of the traced curve. Stop rules are regions proved to lie in a basin:
  Theorem A example:  max p < s  -> bottom attractor (order sandwich between diagonal points),
                      min p > s  -> (1,1)  (Theorem basins (a)).
  Theorem B example:  min p <= eps or max p < s -> (0,0)  (strip lemma; Theorem basins (b)),
                      min p > s  -> (1,1).
Usage: nice -n 10 python general_w_examples.py
"""
import math, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
from model import Model, diag_zeros
from scipy.integrate import solve_ivp

mp.mp.dps = 60
lg = lambda p: math.log(p/(1-p)); ex = lambda t: 1/(1+math.exp(-t))
AX = sorted(set([10**(-k/8) for k in range(8, 81)] + [i/200 for i in range(1, 200)] + [1-10**(-k/8) for k in range(8, 81)]))

def mpmodel(M):
    f = mp.mpf
    par = tuple(f(v) for v in M.par) if isinstance(M.par, tuple) else f(M.par)
    return Model(M.fam, par, f(M.rho), f(M.eta), f(M.tau), G=f(M.G), L=f(M.L), lam=f(M.lam), m=mp)

def Ls_check(M):
    """strict (L_s): (q w')' > 0 and ((1-q) w')' < 0 on a log-refined grid of (0,1), 60 digits"""
    Mm = mpmodel(M); worst1 = worst2 = mp.inf
    for q in AX:
        q = mp.mpf(q)
        a = Mm.w1(q) + q*Mm.w2(q); b = -Mm.w1(q) + (1-q)*Mm.w2(q)
        worst1 = min(worst1, a/Mm.w1(q)); worst2 = min(worst2, -b/Mm.w1(q))
    return float(worst1), float(worst2)

def D_tail(M, kmax=400):
    out = []
    for k in range(6, kmax+1, 2):
        with mp.workdps(2*k + 40):
            Mm = mpmodel(M); out.append((k, int(mp.sign(Mm.D(mp.mpf(10)**(-k))))))
    return out

def trace(M, s, eps=1e-7):
    ev = lambda t, th: min(ex(th[0]) - 1e-12, 1 - 1e-12 - ex(th[1])); ev.terminal = True
    sol = solve_ivp(lambda t, th: [-v for v in M.F(th)], (0, 1e9), [lg(s-eps), lg(s+eps)], method='LSODA',
                    rtol=1e-11, atol=1e-13, events=ev, max_step=1e4)
    P = [(ex(a), ex(b)) for a, b in zip(sol.y[0], sol.y[1])]
    return sorted(P + [(b, a) for a, b in P]), P[-1], min(M.X(x, y) for x, y in P[1:])

def height(curve, x):
    """extended curve: 1 to the left of the backward end, linear interpolation in between"""
    if x <= curve[0][0]: return 1.0
    if x >= curve[-1][0]: return curve[-1][1]
    lo, hi = 0, len(curve)-1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if curve[mid][0] < x: lo = mid
        else: hi = mid
    (x0, y0), (x1, y1) = curve[lo], curve[hi]
    return y0+(y1-y0)*(x-x0)/(x1-x0) if x1 > x0 else y0

def run_grid(M, rules, curve, labels, n=20, T=1e10):
    agree = dis = unres = 0; counts = {}
    for i in range(n):
        for j in range(n):
            p0 = ((i+.5)/n, (j+.5)/n)
            pred = labels[1] if p0[1] > height(curve, p0[0]) else labels[0]
            out = None
            for name, fn in rules:
                if fn(list(p0)) < 0: out = name; break
            if out is None:
                evs = []
                for name, fn in rules:
                    ev = (lambda fn: (lambda t, th: fn([ex(q) for q in th])))(fn)
                    ev.terminal = True; ev.direction = -1; evs.append(ev)
                sol = solve_ivp(lambda t, th: M.F(th), (0, T), [lg(p0[0]), lg(p0[1])], method='LSODA',
                                rtol=1e-10, atol=1e-12, events=evs)
                for k, (name, fn) in enumerate(rules):
                    if len(sol.t_events[k]): out = name; break
            if out is None: unres += 1; print("     unresolved", p0); continue
            counts[out] = counts.get(out, 0) + 1
            if out == pred: agree += 1
            else: dis += 1; print("     DISAGREE", p0, "pred", pred, "got", out, "H(x)=%.5f" % height(curve, p0[0]))
    print("   grid %dx%d: %s; agree %d, disagree %d, unresolved %d" % (n, n, counts, agree, dis, unres))

# =========================================================== Theorem A example (cooperative)
for fam, par, rho, eta, tau, G in [
        ('mix', (0.7269539563111638, 0.28188065201826557), 0.4790168113362231, 0.21890766210558965, 0.19327855238073494, 3.598498424074206),
        ('prelec', 0.5033571506425615, 0.5694342995942449, 0.3296158678266894, 0.22545430871614602, 7.566326113912208)]:
    M = Model(fam, par, rho, eta, tau, G=G, L=1.0, lam=2.25)
    print("\n== Theorem A example: %s par=%s rho=%.4f eta=%.4f tau=%.4f (G,L,lam)=(%.4f,1,2.25)" % (fam, par, rho, eta, tau, G))
    print("   (L_s) margins min (qw')'/w' = %.3e, min -((1-q)w')'/w' = %.3e" % Ls_check(M))
    zs, p0, p1 = diag_zeros(M, n=20000)
    print("   zeros of D:", [(float('%.6g' % z), p) for z, p in zs], " D>0 near 1e-6:", p0, " near 1:", p1)
    tail = D_tail(M)
    print("   sign of D(10^-k), k=6..400 (60 digits): all", set(s for k, s in tail))
    Xmin = min(M.X(x, y) for x in AX for y in AX + [1.0])
    print("   min X over %d grid points (edge y=1 included): %.4f" % (len(AX)*(len(AX)+1), Xmin))
    z1, s = zs[0][0], zs[1][0]
    curve, end, Xb = trace(M, s)
    print("   saddle %.6g: traced branch ends at (%.3g, %.10f); min X on branch %.4f" % (s, end[0], end[1], Xb))
    rules = [('sink', lambda p: max(p) - s + 1e-9), ('(1,1)', lambda p: s + 1e-9 - min(p))]
    run_grid(M, rules, curve, ('sink', '(1,1)'))

# =========================================================== Theorem B example (edge endpoint)
for fam, par, rho, eta, tau, G in [
        ('prelec', 0.7250529723487589, 0.5308016809603548, 0.2593340392557618, 0.12060915622830215, 2.7669971264937487),
        ('mix', (0.6238260370156932, 0.2021541098065472), 0.7058985534062868, 0.8255323735331079, 0.22876854573155514, 2.4053204868715716)]:
    M = Model(fam, par, rho, eta, tau, G=G, L=1.0, lam=2.25)
    print("\n== Theorem B example: %s par=%s rho=%.4f eta=%.4f tau=%.4f (G,L,lam)=(%.4f,1,2.25)" % (fam, par, rho, eta, tau, G))
    print("   (L_s) margins: %.3e, %.3e" % Ls_check(M))
    zs, p0, p1 = diag_zeros(M, n=20000)
    print("   zeros of D:", [(float('%.6g' % z), p) for z, p in zs], " D>0 near 1e-6:", p0, " near 1:", p1)
    print("   sign of D(10^-k), k=6..400 (60 digits): all", set(s for k, s in D_tail(M)))
    s = zs[-1][0]
    # edge function and its zeros below s
    qs = [q for q in AX if q < s]
    ez = [(a, b) for a, b in zip(qs, qs[1:]) if M.g(a, 1.0)*M.g(b, 1.0) < 0]
    print("   sign changes of g(.,1) on (0,s):", ["in (%.5g, %.5g) (%s)" % (a, b, 'up' if M.g(a, 1.0) < 0 else 'down') for a, b in ez])
    # strip condition (S): g(x,y) < 0 and g(y,x) < 0 for x <= eps, all y in (0,1]
    eps = None
    for e_try in [3e-2, 2e-2, 1e-2, 5e-3, 2e-3, 1e-3, 1e-4]:
        xs = [x for x in AX if x <= e_try] + [e_try]
        if all(M.g(x, y) < 0 and M.g(y, x) < 0 for x in xs for y in AX + [1.0]):
            eps = e_try; break
    print("   strip condition (S) holds on the grid with eps =", eps)
    ell, v = s - 0.005, s + 0.005
    W = [(x, y) for x in AX for y in AX + [1.0] if eps < min(x, y) < v and max(x, y) > ell]
    XW = min(M.X(x, y) for x, y in W)
    Xall = min(M.X(x, y) for x in AX for y in AX)
    print("   min X on W = {eps<min<v, max>ell} (%d pts, edge y=1 incl.): %.4f ; min X on whole grid: %.3g" % (len(W), XW, Xall))
    curve, end, Xb = trace(M, s)
    print("   saddle %.6g: traced branch ends at (%.6g, 1-%.1e); min X on branch %.4f" % (s, end[0], 1-end[1], Xb))
    rules = [('(0,0)', lambda p: min(min(p) - eps, max(p) - s + 1e-9)), ('(1,1)', lambda p: s + 1e-9 - min(p))]
    run_grid(M, rules, curve, ('(0,0)', '(1,1)'))
    # the edge segment left of the endpoint belongs to the basin of (0,0)
    e0 = end[0]
    for x in [e0*0.2, e0*0.6, e0*0.9, e0*1.1, e0*1.5]:
        for d in [1e-3, 1e-6]:
            p0 = (x, 1-d)
            pred = '(1,1)' if p0[1] > height(curve, x) else '(0,0)'
            evs = []
            for name, fn in rules:
                ev = (lambda fn: (lambda t, th: fn([ex(q) for q in th])))(fn); ev.terminal = True; ev.direction = -1; evs.append(ev)
            out = next((nm for nm, fn in rules if fn(list(p0)) < 0), None)
            if out is None:
                sol = solve_ivp(lambda t, th: M.F(th), (0, 1e11), [lg(x), lg(1-d)], method='LSODA', rtol=1e-10, atol=1e-13, events=evs)
                out = next((rules[k][0] for k in range(2) if len(sol.t_events[k])), 'unresolved')
            print("     start (%.5g, 1-%.0e): predicted %s, got %s" % (x, d, pred, out))
