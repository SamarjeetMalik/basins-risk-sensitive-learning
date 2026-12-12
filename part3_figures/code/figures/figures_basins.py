"""All figures of the basins paper (vector PDFs in ../figs).  Uses model.py (the shared model) and sharing_branches.py.
Needs numpy, scipy, matplotlib, mpmath and a LaTeX installation (text.usetex).  Output is deterministic (no dates in the PDFs).

  schematic.pdf  Figure 4.1  SCHEMATIC of Theorem 4.2; no model is solved.
  cross.pdf      Figure 5.1  (a) numerical; (b) schematic of the definition of the cross.
  sharing.pdf    Figure 7.1  numerical.  (b) draws z against T(z), so it contains every interior equilibrium (see sharing_branches.py).
  examples.pdf   Figure 8.1  numerical.

Numerical methods
  Boundary curves: backward integration of the logit field from a saddle (or touch point), started `off` away in the direction (-1,1);
      LSODA, rtol 1e-11, atol 1e-13, until a logit reaches `stop` (the values are in the calls; defaults: off 1e-6, stop 9, T 1e9).  The script fails if a curve stops
      early or is not monotone, beyond 1e-12.  The shading joins each end of a curve to its corner or edge point by a straight line.
  Equilibria: brentq on sign changes of D (20000 points on [1e-4, 1-1e-5]), scipy's default tolerances (xtol 2e-12, rtol 8.9e-16).
      The touch point and C* in Figure 8.1(a) come from touch_values().  The Prelec saddle is bracketed by [0.7, 0.95].
      The edge zero of g(.,1) is bracketed by [0.03, 0.06],
      and the trap at tau = 0 in Figure 7.1(b) by [0.1, 0.12].
  Sign of X: 1601 x 1601 grid on [1/1601, 1]^2; X is clipped to [-1, 0.02] for plotting only, and the edge is the interpolated X = 0 contour.
  Trajectories: scipy RK45 on dp/dt rescaled to unit speed, rtol 1e-9, atol 1e-11, max_step 0.01, from the seeds in flow().
      Lines stop 0.008 from an edge of the square, and where p2 - p1 = 0.02.  Lines shorter than 0.09 are not drawn.
None of this is an interval proof.   Run: python -I -B figures_basins.py"""
import os, sys, math, numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Patch
from matplotlib.lines import Line2D
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from model import Model
OUT = os.path.join(HERE, '..', '..', 'manuscript', 'figs')   # changed for the Nonlinearity tree; was ../figs in the repository
# matplotlib builds its font-subset names from Python's randomised hash, so identical figures would give different files.  Use a fixed hash.
import hashlib
from matplotlib.backends.backend_pdf import PdfFile
def _prefix(charset):
    h = int(hashlib.sha256(repr(sorted(map(str, charset))).encode()).hexdigest(), 16)
    return ''.join(chr(65 + h // 26**k % 26) for k in range(6)) + '+'
PdfFile._get_subset_prefix = staticmethod(_prefix)
plt.rcParams.update({'text.usetex': True, 'font.family': 'serif', 'text.latex.preamble': r'\usepackage{amsmath}', 'font.size': 9,
                     'axes.titlesize': 9.5, 'axes.labelsize': 9.5, 'xtick.labelsize': 8.5, 'ytick.labelsize': 8.5, 'legend.fontsize': 8.5,
                     'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'legend.frameon': False, 'hatch.linewidth': .5})
W = 5.125                                                     # text width of the class, so fonts print at the sizes above
RED, BLUE, FLOW, AMBER, INK = '#B2182B', '#0072B2', '#66798D', '#C77700', '#222222'
NEGF, NEGH = '#D4D4D4', '#3A3A3A'                                 # X<0 regions: light grey fill, dark grey hatch
LOW, MID, UP, CROSS = '#B8D3EC', '#EBEBEB', '#FDF0E3', '#D5E8E0'   # basin fills, and the fill of the cross or of W
lg = lambda p: math.log(p/(1-p)); ex = lambda t: 1/(1+np.exp(-t))

# ---------------------------------------------------------------- numerics
def zeros(M, n=20000, lo=1e-4, hi=1-1e-5):
    z = np.linspace(lo, hi, n); d = np.array([M.D(v) for v in z])
    return [brentq(M.D, z[i], z[i+1]) for i in range(n-1) if d[i]*d[i+1] < 0]

def curve(M, s, off=1e-6, stop=9., T=1e9):
    """Curve through the diagonal point s, traced backward; returns x (increasing) and y for both halves."""
    ev = lambda t, th: stop - np.abs(th).max(); ev.terminal = True
    sol = solve_ivp(lambda t, th: [-v for v in M.F(th)], (0, T), [lg(s)-off, lg(s)+off], events=ev, method='LSODA', rtol=1e-11, atol=1e-13)
    P = ex(sol.y); assert sol.status == 1, 'the curve stopped before it reached the edge'
    assert (np.diff(P[0]) <= 1e-12).all() and (np.diff(P[1]) >= -1e-12).all()
    return np.r_[P[0][::-1], P[1]], np.r_[P[1][::-1], P[0]]

# ---------------------------------------------------------------- drawing
def square(a, title):
    a.set_xlim(0, 1); a.set_ylim(0, 1); a.set_aspect('equal'); a.set_xticks([0, .5, 1]); a.set_yticks([0, .5, 1])
    a.set_xlabel('$p_1$', labelpad=1); a.set_title(title, pad=7)
    a.set_ylabel("$p_2$", labelpad=2)
sink = lambda a, x, y=None, **k: a.plot([x], [x if y is None else y], 'o', **{**dict(ms=5.5, mfc=BLUE, mec=INK, mew=.8, zorder=9, clip_on=False), **k})
saddle = lambda a, x, y=None, **k: a.plot([x], [x if y is None else y], 'o', **{**dict(ms=5.5, mfc='w', mec=INK, mew=1., zorder=9, clip_on=False), **k})
touch = lambda a, x, y=None, **k: a.plot([x], [x if y is None else y], 's', **{**dict(ms=5.5, mfc='w', mec=INK, mew=1., zorder=9, clip_on=False), **k})
edgept = lambda a, x, y, **k: a.plot([x], [y], 'D', **{**dict(ms=4.8, mfc=AMBER, mec=INK, mew=.8, zorder=10, clip_on=False), **k})

def head(a, p, q, color, ms=9):
    a.annotate('', q, p, arrowprops=dict(arrowstyle='-|>', color=color, lw=0, mutation_scale=ms, shrinkA=0, shrinkB=0), zorder=7)
def boundary(a, X, Y, c, at=(.22,), **k):
    """Boundary curve with arrowheads pointing along the curve toward the diagonal point c (p1 = at, and its mirror image)."""
    a.plot(X, Y, color=RED, lw=1.6, zorder=6, **k)
    for t in at:
        u, v = t*c, t*c + .02; y = np.interp([u, v], X, Y); head(a, (u, y[0]), (v, y[1]), RED); head(a, (y[0], u), (y[1], v), RED)
def diagonal(a, pts, signs, at=.5):
    """Diagonal orbits.  pts = end points of the gaps, signs = sign of D on each gap."""
    for p, q, s in zip(pts[:-1], pts[1:], signs):
        a.plot([p, q], [p, q], color=BLUE, lw=1.1, zorder=5); m = p+at*(q-p); h = min(.012, (q-p)/8)*(1 if s > 0 else -1)
        if q - p > .05: head(a, (m-h, m-h), (m+h, m+h), BLUE, 8)
def basin_side(M, s, sd):
    """+1 or -1: follow a start forward until both probabilities are above s (upper basin) or both are below s (lower basin)."""
    up = lambda t, th: min(th) - lg(s); lo = lambda t, th: lg(s) - max(th); up.terminal = lo.terminal = True
    th = [lg(sd[0]), lg(sd[1])]
    if up(0, th) > 0: return 1
    if lo(0, th) > 0: return -1
    z = solve_ivp(lambda t, q: M.F(q), (0, 1e9), th, events=(up, lo), method='LSODA', rtol=1e-10, atol=1e-12)
    assert z.status == 1, 'a start has not entered either square'
    return 1 if len(z.t_events[0]) else -1

def check_boundary(M, s, xx, yy, d=.01, n=24):
    """Test starts a distance d on each side of the boundary, at n places spread along its whole length (both halves), and fail if
    basin_side disagrees.  Starts within .003 of an edge of the square are skipped.  Returns the number of starts tested."""
    t = np.r_[0, np.cumsum(np.hypot(np.diff(xx), np.diff(yy)))]; r = (np.arange(n) + .5)/n*t[-1]; c = lambda q: np.array([np.interp(q, t, xx), np.interp(q, t, yy)]); k = 0
    for q in r:
        v = c(q + 1e-3) - c(q - 1e-3); nrm = np.array([-v[1], v[0]])/np.hypot(*v)            # points up and to the right
        for sg in (1, -1):
            P = c(q) + sg*d*nrm
            if P.min() < .003 or P.max() > .997: continue
            assert basin_side(M, s, P) == sg, 'the boundary is wrong near (%.3f, %.3f)' % tuple(c(q))
            k += 1
    assert k >= n; return k

def flow(a, M, s, xx, yy, sep=.052):
    """Trajectories of the model, integrated in arc length (so they show paths and directions, not speeds).  They are traced above the
    diagonal and mirrored.  A line is cut where it comes too close to an earlier line, the diagonal or the boundary (xx, yy).
    That only affects which parts are drawn.  Because of these cuts, a drawn line can't reach the boundary.  So the shading is tested
    separately: each drawn line's seed and its mirror image are followed forward to find their basin (basin_side).  The script fails if
    either answer disagrees with the shading at that point."""
    def f(t, q):
        x, y = q; u, w = (x*(1-x))**2*M.g(x, y), (y*(1-y))**2*M.g(y, x); n = math.hypot(u, w); return [u/n, w/n]
    edge = lambda t, q: min(q[0], 1-q[1]) - .008
    diag = lambda t, q: q[1] - q[0] - .02
    for e_ in (edge, diag): e_.terminal = True
    t = np.r_[0, np.cumsum(np.hypot(np.diff(xx), np.diff(yy)))]; r = np.linspace(0, t[-1], 400)
    pts = [np.c_[np.interp(r, t, xx), np.interp(r, t, yy)], np.c_[(d := np.linspace(0, 1, 300)), d]]; side = lambda q: np.sign(q[:, 1] - np.interp(q[:, 0], xx, yy))
    S = np.linspace(.03, .97, 24); seeds = [(x, y) for x in S for y in S if y > x + .05]; seeds.sort(key=lambda q: (abs(q[0]+q[1]-1) + abs(q[1]-q[0]-.5), q)); n = 0
    for sd in seeds:
        P = np.vstack(pts)
        if np.hypot(*(P - sd).T).min() < sep: continue
        half = []
        for sg in (-1, 1):
            z = solve_ivp(lambda t_, q: [sg*v for v in f(t_, q)], (0, 1.6), list(sd), events=(edge, diag), rtol=1e-9, atol=1e-11, max_step=.01)
            assert z.success; q = z.y.T; near = np.hypot(q[:, None, 0] - P[None, :, 0], q[:, None, 1] - P[None, :, 1]).min(1) < .45*sep
            half.append(q[:int(np.argmax(near))] if near.any() else q)
        L = np.vstack([half[0][::-1], half[1][1:]]); ln = np.hypot(*np.diff(L, axis=0).T).sum()
        if len(L) < 4 or ln < .09: continue
        assert len(set(side(L))) == 1, 'a drawn line has points on both sides of the boundary'
        for q0 in (sd, sd[::-1]): assert basin_side(M, s, q0) == side(np.array([q0]))[0], 'the shading is wrong at a seed'
        pts += [L]; n += 1; k = int(np.searchsorted(np.cumsum(np.hypot(*np.diff(L, axis=0).T)), .55*ln)); k = min(max(k, 1), len(L)-2)
        for c in ((0, 1), (1, 0)):
            G = L[:, c]; a.plot(G[:, 0], G[:, 1], color=FLOW, lw=.55, zorder=2)
            a.annotate('', G[k+1], G[k-1], arrowprops=dict(arrowstyle='-|>', color=FLOW, lw=0, mutation_scale=5.5, shrinkA=0, shrinkB=0), zorder=2.5)
    return 2*n
def label(a, x, y, s, **k):
    k = {**dict(ha='center', va='center', fontsize=8.5, color=INK, zorder=11), **k}
    a.text(x, y, s, bbox=dict(boxstyle='square,pad=.12', fc=k.pop('bg', 'w'), ec='none', alpha=.88), **k)
def save(fig, name):
    fig.savefig(os.path.join(OUT, name), metadata={'CreationDate': None, 'ModDate': None}); plt.close(fig)
def handles(*which):
    mk = lambda m, f, l, ms=5.5: Line2D([], [], ls='', marker=m, mfc=f, mec=INK, mew=.9, ms=ms, label=l)
    H = dict(sink=mk('o', BLUE, 'sink type'), stable=mk('o', BLUE, 'stable'), attr=mk('o', BLUE, 'attractor'), saddle=mk('o', 'w', 'saddle type'), usaddle=mk('o', 'w', 'saddle'),
             touch=mk('s', 'w', 'touch point'), edge=mk('D', AMBER, 'zero of $g(\\cdot,1)$ on an edge', 4.8),
             bnd=Line2D([], [], color=RED, lw=1.6, label='boundary curve'), nbnd=Line2D([], [], color=RED, lw=1.6, label='boundary (traced numerically)'),
             diag=Line2D([], [], color=BLUE, lw=1.1, label='diagonal flow'), flow=Line2D([], [], color=FLOW, lw=.8, label='trajectories (numerical)'),
             neg=Patch(fc=NEGF, ec=NEGH, hatch='/////', lw=.8, label='$X<0$ (grid)'), drain=Patch(fc='none', ec='#666666', hatch='.....', lw=.6, label='drained regions $\\Omega_-$, $\\Omega_+$'))
    return [H[w] for w in which]

# ---------------------------------------------------------------- Figure 4.1 (schematic)
def fig_schematic():
    Z = [.14, .36, .54, .73, .88]; eps = [-1, 1, -1, 1]; l, v = .27, .80       # any sorted points, with l < zeta_2 and v > zeta_4
    x = np.linspace(0, 1, 801); lam = lambda c: (lambda t: (1 - t**(math.log(2)/math.log(1/c)))**(math.log(1/c)/math.log(2)))
    y2, y4 = lam(Z[1])(x), lam(Z[3])(x)
    # checks against Theorem 4.2: symmetric, decreasing, through (c,c), ordered and disjoint, and outside the drained corners
    for c, y in ((Z[1], y2), (Z[3], y4)):
        assert abs(lam(c)(c) - c) < 1e-12 and np.abs(lam(c)(y) - x).max() < 1e-9 and (np.diff(y) < 0).all()
        assert not ((x <= l) & (y <= l)).any() and not ((x >= v) & (y >= v)).any()
    assert (y2[1:-1] < y4[1:-1]).all() and Z[0] < l < Z[1] and Z[3] < v < Z[4]
    fig, ax = plt.subplots(1, 2, figsize=(W, 3.12)); fig.subplots_adjust(.088, .245, .985, .905, .24)
    for a in ax:
        for q, s in ((0, l), (v, 1-v)): a.add_patch(Rectangle((q, q), s, s, fc='none', ec='#666666', hatch='.....', lw=.6, zorder=3))
        diagonal(a, [0] + Z + [1], [1] + eps + [-1])
        for i, z in enumerate(Z): (sink if i % 2 == 0 else saddle)(a, z)
    a, b = ax
    a.set_facecolor(CROSS)
    for q, s in ((0, l), (v, 1-v)): a.add_patch(Rectangle((q, q), s, s, fc='w', lw=0, zorder=1))
    square(a, '(a) what is assumed')
    label(a, .27, .70, '$W$: $X>0$', bg=CROSS, fontsize=9.5)
    a.annotate('$\\Omega_-$: all starts reach $\\zeta_1$;\n$X$ may be negative', (.20, .05), (.34, .10), fontsize=8.5, va='center', ha='left', zorder=11, arrowprops=dict(arrowstyle='-', lw=.6))
    a.annotate('$\\Omega_+$: all starts reach $\\zeta_5$;\n$X$ may be negative', (.85, .95), (.74, .925), fontsize=8.5, va='center', ha='right', zorder=11, arrowprops=dict(arrowstyle='-', lw=.6))
    for i, z in enumerate(Z): a.text(z + .03, z - .03, '$\\zeta_%d$' % (i+1), fontsize=9, ha='left', va='top', zorder=11, bbox=dict(boxstyle='square,pad=.04', fc='w' if i in (0, 4) else CROSS, ec='none', alpha=.8))
    b.fill_between(x, 0, y2, color=LOW, lw=0, zorder=1); b.fill_between(x, y2, y4, color=MID, lw=0, zorder=1); b.fill_between(x, y4, 1, color=UP, lw=0, zorder=1)
    boundary(b, x, y2, Z[1], at=(.28,)); boundary(b, x, y4, Z[3], at=(.45,)); square(b, '(b) what follows')
    label(b, .44, .09, 'basin of $\\zeta_1$', bg=LOW, fontsize=9); label(b, .31, .66, 'basin of $\\zeta_3$', bg=MID, fontsize=9); label(b, .64, .955, 'basin of $\\zeta_5$', bg=UP, fontsize=9)
    b.annotate('$\\Lambda_2=\\Lambda_3$', (.6, float(np.interp(.6, x, y2))), (.66, .29), color=RED, fontsize=9.5, zorder=11, ha='left', va='center', arrowprops=dict(arrowstyle='-', lw=.6, color=RED)); b.annotate('$\\Lambda_4=\\Lambda_5$', (.93, float(np.interp(.93, x, y4))), (.76, .56), color=RED, fontsize=9.5, zorder=11, ha='center', bbox=dict(boxstyle='square,pad=.06', fc=MID, ec='none'), va='center', arrowprops=dict(arrowstyle='-', lw=.6, color=RED))
    b.text(Z[1]+.04, Z[1]+.005, '$\\zeta_2$', fontsize=9, va='center', zorder=11); b.text(Z[3]-.045, Z[3]+.005, '$\\zeta_4$', fontsize=9, va='center', ha='right', zorder=11)
    for i in (0, 2, 4): b.text(Z[i]+.03, Z[i]-.03, '$\\zeta_%d$' % (i+1), fontsize=9, ha='left', va='top', zorder=11, bbox=dict(boxstyle='square,pad=.04', fc=(LOW, MID, UP)[i//2], ec='none', alpha=.8))
    fig.legend(handles=handles('attr', 'usaddle', 'diag', 'bnd', 'drain'), loc='lower center', ncol=3, columnspacing=1.4, handlelength=1.8, bbox_to_anchor=(.53, -.005))
    save(fig, 'schematic.pdf'); return dict(Z=Z, l=l, v=v, curve='x^a+y^a=1, a=ln2/ln(1/c)')

# ---------------------------------------------------------------- Figure 5.1
def fig_cross():
    M = Model('power', .005, .25, 1., .5, C=.4659); z = zeros(M); assert len(z) == 3; s = z[1]; info = dict(zeros=[round(v, 4) for v in z])
    n = 1601; v = np.arange(1, n+1)/n; A, B = np.meshgrid(v, v); Xg = M.X(A, B)
    cr = (np.maximum(A, B) >= s) & (np.minimum(A, B) <= s); neg = Xg < 0
    info['grid min of X/gamma on the cross'] = float(Xg[cr].min()/.005); info['grid min of X on the whole square'] = float(Xg.min())
    lowr = neg & (np.maximum(A, B) < s); upr = neg & (np.minimum(A, B) > s); info['grid points with X<0: in the cross / lower corner / upper corner'] = (int((neg & cr).sum()), int(lowr.sum()), int(upr.sum()))
    assert not (neg & cr).any() and (neg == (lowr | upr)).all()
    info['extent of X<0, lower'] = (round(float(A[lowr].min()), 3), round(float(A[lowr].max()), 3)); info['extent of X<0, upper'] = (round(float(A[upr].min()), 3), round(float(A[upr].max()), 3))
    fig, (a, b) = plt.subplots(1, 2, figsize=(W, 3.28)); fig.subplots_adjust(.088, .285, .985, .91, .24)
    cx, cy = curve(M, s, off=1e-4, stop=9, T=1e12); X_, Y_ = np.r_[0, cx, 1], np.r_[1, cy, 0]
    a.fill_between(X_, 0, Y_, color=LOW, lw=0, zorder=0); a.fill_between(X_, Y_, 1, color=UP, lw=0, zorder=0); info['starts tested beside the boundary'] = check_boundary(M, s, X_, Y_); info['trajectories drawn'] = flow(a, M, s, X_, Y_)
    XC = np.clip(Xg, -1, .02); a.contourf(v, v, XC, levels=[-1, 0], colors=[NEGF], alpha=.85, zorder=3)
    h = a.contourf(v, v, XC, levels=[-1, 0], colors='none', hatches=['/////'], zorder=3.1); h.set_edgecolor(NEGH); h.set_linewidth(0)
    a.contour(v, v, XC, levels=[0], colors=[NEGH], linewidths=.9, zorder=4)
    for f in (a.axhline, a.axvline): f(s, color='#444444', lw=.8, ls=(0, (4, 3)), zorder=4)
    boundary(a, cx, cy, s, at=(.5,)); diagonal(a, [0]+z+[1], [1, -1, 1, -1]); sink(a, z[0]); sink(a, z[2]); saddle(a, s)
    square(a, '(a) one example (numerical)')
    label(a, .215, .205, '$X<0$', bg='w', fontsize=8); a.annotate('$X<0$', (.875, .965), (.755, .972), fontsize=7, ha='center', va='center', zorder=7, arrowprops=dict(arrowstyle='-', lw=.5), bbox=dict(boxstyle='square,pad=.08', fc='w', ec='none'))
    label(a, .42, .972, 'to $(%.3f,%.3f)$' % (z[2], z[2]), bg=UP, fontsize=7)
    a.text(s - .022, .30, '$p_1=\\sigma_-=\\sigma_+$', fontsize=8, rotation=90, ha='center', va='center', zorder=6, bbox=dict(boxstyle='square,pad=.08', fc='w', ec='none'))
    s1, s2 = .44, .66; b.set_facecolor('#BFDDCF')
    for q, t in ((0, s1), (s2, 1-s2)): b.add_patch(Rectangle((q, q), t, t, fc='w', ec='#666666', hatch='.....', lw=.7, zorder=1))
    square(b, '(b) the general cross $K_\\times$ (schematic)'); b.set_xticks([0, s1, s2, 1]); b.set_yticks([0, s1, s2, 1])
    T = ['$0$', '$\\sigma_-$', '$\\sigma_+$', '$1$']; b.set_xticklabels(T, fontsize=9.5); b.set_yticklabels(T, fontsize=9.5)
    for t in (s1, s2):
        b.plot([t, t], [0, 1], color='#444444', lw=.8, ls=(0, (4, 3)), zorder=2); b.plot([0, 1], [t, t], color='#444444', lw=.8, ls=(0, (4, 3)), zorder=2)
    saddle(b, s1); saddle(b, s2)
    label(b, s1/2, s1/2, 'reaches $\\zeta_1$;\n$X$ may be\nnegative'); label(b, (1+s2)/2, (1+s2)/2, 'reaches $\\zeta_N$;\n$X$ may be\nnegative', fontsize=8)
    label(b, .22, .83, '$K_\\times$: $X>0$', bg='#BFDDCF', fontsize=9.5); label(b, .83, .33, '$K_\\times$:\n$X>0$', bg='#BFDDCF', fontsize=9.5); label(b, .55, .55, '$K_\\times$', bg='#BFDDCF', fontsize=9.5)
    fig.legend(handles=handles('attr', 'usaddle', 'diag', 'flow', 'neg', 'nbnd') + [Patch(fc='w', ec='#666666', hatch='.....', lw=.6, label='corner outside $K_\\times$')],
               loc='lower center', ncol=3, columnspacing=1.2, handlelength=1.7, bbox_to_anchor=(.52, -.005))
    save(fig, 'cross.pdf'); return info

# ---------------------------------------------------------------- Figure 7.1
def fig_sharing():
    import sharing_branches as sb
    from mpmath import mpf
    fig = plt.figure(figsize=(W, 3.2)); a = fig.add_axes([.088, .30, .40, .62]); b = fig.add_axes([.59, .30, .395, .62]); info = {}
    mk = lambda t: Model('power', .25, .5, 1., t, C=.4)
    S = [(.32, '-', '#9E9AC8'), (.36, '--', '#807DBA'), (.40, '-.', '#6A51A3'), (.44, (0, (1, 1.1)), '#3F007D')]   # light to dark: more sharing
    for t, ls, c in S:
        z = zeros(mk(t)); assert len(z) == 2; info[t] = [round(q, 4) for q in z]
        X, Y = curve(mk(t), z[1]); info['starts tested beside the boundary at tau = %.2f' % t] = check_boundary(mk(t), z[1], np.r_[0, X, 1], np.r_[1, Y, 0]); a.plot(X, Y, ls=ls, color=c, lw=1.7, label=r'$\tau=%.2f$' % t, zorder=4)
        sink(a, z[0], mfc=c); saddle(a, z[1], mec=c, mew=1.3); sink(b, t, z[0], mfc=c, ms=4.5); saddle(b, t, z[1], mec=c, mew=1.2, ms=4.5)
    square(a, '(a) basin boundaries'); a.text(.97, .97, 'above: to $(1,1)$', ha='right', va='top', fontsize=8.5); a.text(.03, .035, 'below: to the trap', fontsize=8.5)
    hl = a.get_legend_handles_labels()[0] + [Line2D([], [], ls='', marker='o', mfc=INK, mec=INK, mew=.8, ms=5, label='trap'), Line2D([], [], ls='', marker='o', mfc='w', mec=INK, mew=1.2, ms=5, label='saddle')]
    a.legend(handles=hl, ncol=3, loc='upper center', bbox_to_anchor=(.5, -.2), columnspacing=.8, handlelength=2.0)
    (zf1, tf1), (zf2, tf2) = sb.folds(); info['folds (z, tau)'] = [(float(zf1), float(tf1)), (float(zf2), float(tf2))]
    f1, f2 = float(zf1), float(zf2); z0 = brentq(lambda q: float(sb.T(mpf(q))), .1, .12)
    tr = lambda lo, hi, n: (lambda q: ([float(sb.T(mpf(float(i)))) for i in q], q))(np.linspace(lo, hi, n))
    br = [tr(z0, f1, 250), tr(f1, f2, 350), tr(f2, 1., 120)]
    assert all((np.diff(t)*sg > 0).all() for (t, _), sg in zip(br, (1, -1, 1)))
    def draw(ax, lw=1.6, clip=False):
        for (t, q), ls in zip(br, ('-', (0, (4, 1.6)), '-')): ax.plot(t, q, color=INK, lw=lw, ls=ls, zorder=4)
        ax.plot([.3, .5], [1, 1], color=AMBER, lw=2.2, zorder=3, clip_on=clip, solid_capstyle='butt')
    draw(b); b.axvspan(float(tf1), .5, color=UP, lw=0, zorder=0); touch(b, float(tf1), f1, ms=5)
    b.set_xlim(0, .5); b.set_ylim(0, 1); b.set_xticks([0, .1, .2, .3, .4, .5]); b.set_xlabel(r'sharing $\tau$', labelpad=1); b.set_ylabel('diagonal point $z$', labelpad=3); b.set_title('(b) all interior equilibria', pad=7)
    b.annotate('all starts\nreach $(1,1)$', (.478, .10), (.33, .075), fontsize=8.5, ha='center', va='center', arrowprops=dict(arrowstyle='-', lw=.6))
    b.text(.05, .055, 'trap', fontsize=8.5); b.text(.385, .70, 'saddle', fontsize=8.5)
    q = b.inset_axes([.075, .44, .37, .51]); draw(q, 1.4, True); q.set_xlim(.2985, .302); q.set_ylim(.92, 1.004)
    q.axvline(.3, color='#555555', lw=.6, ls=(0, (1, 1.2)), zorder=1); q.text(.30012, .99, '$\\tau=0.3$\n(exact)', fontsize=7, va='top', ha='left')
    q.annotate('second\nfold', (float(tf2), f2), (.29858, .936), fontsize=7.5, ha='left', va='center', arrowprops=dict(arrowstyle='-', lw=.5, shrinkA=1, shrinkB=3))
    q.yaxis.tick_right(); q.set_xticks([.299, .3, .301]); q.set_xticklabels(['$0.299$', '', '$0.301$']); q.set_yticks([.92, .96, 1]); q.set_yticklabels(['$0.92$', '$0.96$', '$1.00$']); q.tick_params(labelsize=8, length=2, pad=1.5)
    for sp in q.spines.values(): sp.set_visible(True); sp.set_linewidth(.6)
    touch(q, float(tf2), f2, ms=4.8); sink(q, .3, 1., ms=4.8)
    b.annotate('fold\n$\\tau\\approx%.4f$' % float(tf1), (float(tf1) - .004, f1), (.24, .32), fontsize=7.5, ha='center', va='center', arrowprops=dict(arrowstyle='-', lw=.5), zorder=6)
    b.annotate('', (.299, .985), (.232, .95), arrowprops=dict(arrowstyle='-|>', color='#555555', lw=.6, mutation_scale=6, shrinkA=0, shrinkB=0), zorder=6)
    b.legend(handles=[Line2D([], [], color=INK, lw=1.6, label='stable'), Line2D([], [], color=INK, lw=1.6, ls=(0, (4, 1.6)), label='saddle'),
                      Line2D([], [], color=AMBER, lw=2.2, label='$(1,1)$ attracts'), Line2D([], [], ls='', marker='s', mfc='w', mec=INK, mew=.9, ms=5.5, label='fold')], ncol=2, loc='upper center', bbox_to_anchor=(.46, -.2), columnspacing=.9, handlelength=1.9)
    save(fig, 'sharing.pdf'); return info

# ---------------------------------------------------------------- Figure 8.1
def touch_values():
    """sigma and C* (30 digits, then rounded to double precision): the maximum of R_0.35 near 0.48."""
    import mpmath; from mpmath import mp, mpf
    with mp.workdps(30):
        M = Model('power', mpf(1)/4, mpf(1)/2, mpf(1), mpf(35)/100, C=mpf(0), m=mpmath); k = mpf(1)/4*(mpf(1)/2)**(mpf(1)/4)
        R = lambda z: -M.g(z, z)/(k*z**(-mpf(1)/2)); h = mpf(10)**-10
        z = mpmath.findroot(lambda z: (R(z+h) - R(z-h))/(2*h), (mpf('.47'), mpf('.49')), solver='anderson', tol=mpf(10)**-18)
        return float(z), float(R(z))

def fig_examples():
    fig, (a, b) = plt.subplots(1, 2, figsize=(W, 3.2)); fig.subplots_adjust(.088, .255, .975, .91, .24); info = {}
    sig, Cs = touch_values(); M = Model('power', .25, .5, 1., .35, C=Cs); info['sigma, C*'] = (sig, Cs)
    # the touch point is non-hyperbolic along the diagonal; its boundary curve leaves in the direction (-1, 1)
    X, Y = curve(M, sig, off=1e-3); xx = np.r_[0, X, 1]; yy = np.r_[1, Y, 0]
    a.fill_between(xx, 0, yy, color=LOW, lw=0, zorder=0); a.fill_between(xx, yy, 1, color=UP, lw=0, zorder=0); info['starts tested beside the boundary in (a)'] = check_boundary(M, sig, xx, yy); info['trajectories drawn in (a)'] = flow(a, M, sig, xx, yy)
    info['heights .1 .3 .5'] = [round(float(np.interp(q, xx, yy)), 3) for q in (.1, .3, .5)]
    boundary(a, X, Y, sig, at=(.45,)); diagonal(a, [0, sig, 1], [1, 1]); touch(a, sig, ms=6.5); sink(a, 1.); a.plot([0, 1], [1, 0], color='#777777', lw=.6, ls=(0, (1, 1.5)), zorder=3); square(a, '(a) trap and saddle merged')
    label(a, sig+.04, sig+.015, '$(\\bar z,\\bar z)$', ha='left', bg=UP); label(a, .17, .45, 'to $(\\bar z,\\bar z)$\n(curve\nincluded)', bg=LOW); label(a, .76, .90, 'to $(1,1)$', bg=UP)
    # exact parameters of the Prelec example in general_w_examples.py
    M2 = Model('prelec', 0.7250529723487589, 0.5308016809603548, 0.2593340392557618, 0.12060915622830215, G=2.7669971264937487, L=1., lam=2.25)
    s2 = brentq(M2.D, .7, .95); X, Y = curve(M2, s2, stop=20.); e = brentq(lambda q: M2.g(q, 1.), .03, .06)
    assert M2.g(.03, 1.) < 0 < M2.g(.06, 1.); info.update({'saddle': round(s2, 5), 'zero of g(.,1)': e, 'traced curve ends at (p1, 1-p2)': (float(X[0]), 1-float(Y[0]))})
    assert abs(X[0]-e) < 1e-6
    xx = np.r_[0, e, X, 1, 1]; yy = np.r_[1, 1, Y, e, 0]
    b.fill_between(xx, 0, yy, color=LOW, lw=0, zorder=0); b.fill_between(xx, yy, 1, color=UP, lw=0, zorder=0); info['starts tested beside the boundary in (b)'] = check_boundary(M2, s2, xx, yy); info['trajectories drawn in (b)'] = flow(b, M2, s2, xx, yy)
    boundary(b, X, Y, s2, at=(.55,)); diagonal(b, [0, s2], [-1], .8); diagonal(b, [s2, 1], [1]); sink(b, 0.); sink(b, 1.); saddle(b, s2); edgept(b, e, 1); edgept(b, 1, e)
    square(b, '(b) a curve that starts on an edge')
    label(b, .28, .80, '$(e,1)$, $e\\approx0.0436$', bg=LOW); b.plot([.065, .12], [.985, .85], color=INK, lw=.5, zorder=8); label(b, .90, .075, '$(1,e)$', bg=LOW); label(b, .64, .975, 'to $(1,1)$', bg=UP, fontsize=7)
    label(b, .65, .3, 'to $(0,0)$', bg=LOW)
    q = b.inset_axes([.13, .40, .25, .27], zorder=12); q.fill_between(xx, 0, yy, color=LOW, lw=0); q.fill_between(xx, yy, 1, color=UP, lw=0); q.plot(X, Y, color=RED, lw=1.5)
    q.set_xlim(0, .12); q.set_ylim(.985, 1); q.set_xticks([0, .0436, .1]); q.set_xticklabels(['$0$', '$e$', '$0.1$']); q.set_yticks([.99, 1]); q.set_yticklabels(['$0.99$', '$1$']); q.tick_params(labelsize=8, length=2, pad=1.5)
    for sp in q.spines.values(): sp.set_visible(True); sp.set_linewidth(.6)
    edgept(q, e, 1)
    for tl in q.get_xticklabels() + q.get_yticklabels(): tl.set_bbox(dict(boxstyle='square,pad=.08', fc=LOW, ec='none', alpha=.9))
    hs = handles('attr', 'usaddle', 'touch', 'edge', 'nbnd', 'flow', 'diag'); hs[3].set_label('edge point $(e,1)$ or $(1,e)$'); hs[6].set_label('diagonal')
    fig.legend(handles=hs, loc='lower center', ncol=3, columnspacing=1.2, handlelength=1.7, bbox_to_anchor=(.52, -.005))
    save(fig, 'examples.pdf'); return info

if __name__ == '__main__':
    import scipy, mpmath
    print('python %s, numpy %s, scipy %s, matplotlib %s, mpmath %s' % (sys.version.split()[0], np.__version__, scipy.__version__, matplotlib.__version__, mpmath.__version__))
    for f in (fig_schematic, fig_cross, fig_sharing, fig_examples):
        print(f.__name__)
        for k, v in f().items(): print('   %s: %s' % (k, v))
