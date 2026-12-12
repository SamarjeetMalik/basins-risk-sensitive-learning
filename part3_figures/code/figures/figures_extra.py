"""Additional figures for the Nonlinearity version (added 6 December 2026, after the fifth figure review).  Same style and
helpers as figures_basins.py.  Data: logs/derived/*.npz, made by extract_cover_boxes.py, cover_grid.py and delay_maps.py.

  uncert.pdf      supplement: where the 0.43% of Theorem thm:cover that is not certified lies (projections and two slices).
  voxels.pdf      supplement: the same set in 3D at the gamma of one slice (a voxel view).
  delaymap.pdf    main paper, Section 10: sqrt(eps) T_eps over the square at three eps, and a cut through the boundary.
  regimes.pdf     main paper, Section 2: the (tau, C) plane of the running example, split by what the paper proves there.
  depgraph.pdf    main paper, Section 6.4: which results use which, coloured by the kind of support.
  art.png         not for the paper: an escape-time render of the worked example (eps = 1e-6), for a cover or a talk.
  ghost.gif       not for the paper: starts on a grid moving through the ghost at eps = 1e-4 (multimedia supplement, if used).
None of this is an interval proof.   Run (from this folder): python -B figures_extra.py [names]"""
import os, sys, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import figures_basins as F
from figures_basins import plt, Rectangle, Patch, Line2D, Model
from figures_basins import W, RED, BLUE, FLOW, AMBER, INK, LOW, MID, UP
import matplotlib as mpl
from matplotlib.collections import PatchCollection
from matplotlib.colors import LogNorm, ListedColormap, LinearSegmentedColormap, BoundaryNorm
OUT = os.path.join(HERE, '..', '..', 'manuscript', 'figs'); F.OUT = OUT
DER = os.path.join(HERE, '..', '..', 'logs', 'derived'); EXTRA = os.path.join(HERE, '..', '..', 'figures_extra'); os.makedirs(EXTRA, exist_ok=True)
NAMES = ['\\gamma', '\\rho', '\\eta', '\\tau']; O = np.array([.1, .1, .1, .1]); Hc = np.array([.00625, .00625, .00625, .003125]); N = 128
PASSC = ['#F5E39A', '#A8D99A', '#7CCBA2', '#3FA7B5', '#2C6FAE', '#1F3A7A']      # first run, passes 1-5: light to dark
UNC = '#D7301F'

def frame(q):
    for sp in q.spines.values(): sp.set_visible(True); sp.set_linewidth(.6)

# ---------------------------------------------------------------- supplement: where the uncertified set lies
SLICES = [('A', .284375, .4984375), ('B', .896875, .1015625)]            # cell centres of the 128^4 grid; see the caption
def fig_uncert():
    d = np.load(os.path.join(DER, 'cover_grid.npz')); G, adm = d['G'], d['adm']; U = (G == 255)*adm[None]; info = {}
    info['uncertified admissible share on the grid'] = round(float(U.sum()/(N*adm.sum())), 6)
    ax_ = (np.arange(N) + .5)
    cen = [O[k] + Hc[k]*ax_ for k in range(4)]
    fig = plt.figure(figsize=(W, 4.55))
    P = [fig.add_axes([.085 + .285*k, .595, .2, .345]) for k in range(3)]; cb = fig.add_axes([.085 + .285*2 + .212, .595, .011, .345])
    S = [fig.add_axes([.09, .08, .31, .31*W/4.55]), fig.add_axes([.5, .08, .31, .31*W/4.55])]
    pairs = [(2, 3), (0, 2), (0, 3)]; cmap = LinearSegmentedColormap.from_list('reds', mpl.colormaps['Reds'](np.linspace(.18, 1, 256))); cmap.set_bad('#E6E6E6'); cmap.set_under('w'); norm = LogNorm(1e-4, .35)   # Reds from 0.18: visible pink at 1e-4
    A4 = np.broadcast_to(adm[None], U.shape)
    for a, (i, j), lab in zip(P, pairs, 'abc'):
        other = tuple(k for k in range(4) if k not in (i, j))
        num = U.sum(other); den = A4.sum(other)                               # indices (i, j) in increasing order
        sh = np.where(den > 0, num/np.where(den > 0, den, 1), np.nan); sh = np.where((den > 0) & (sh == 0), 1e-9, sh)
        im = a.imshow(sh.T, origin='lower', extent=[.1, .9, .1, .9 if j < 3 else .5], aspect='auto', cmap=cmap, norm=norm, interpolation='nearest')
        a.set_xlabel('$%s$' % NAMES[i], labelpad=1); a.set_ylabel('$%s$' % NAMES[j], rotation=0, va='center'); a.yaxis.set_label_coords(-.30, .5); a.set_title('(%s) share, over all $%s$, $%s$' % (lab, NAMES[other[0]], NAMES[other[1]]), pad=4, fontsize=8)
        a.set_xticks([.1, .5, .9]); a.set_yticks([.1, .5, .9] if j < 3 else [.1, .3, .5]); a.tick_params(labelsize=7.5, length=2.5, pad=2); frame(a)
        info['(%s) max share' % lab] = round(float(np.nanmax(sh)), 4)
    for nm, g0, t0 in SLICES:
        P[2].plot([g0], [t0], marker='o', ms=6, mfc='w', mec=INK, mew=1.1, clip_on=False, zorder=6)
        P[2].annotate(nm, (g0, t0), (g0 + .12, t0 - .07) if nm == 'A' else (g0 - .14, t0 + .07), fontsize=8, ha='center', va='center', annotation_clip=False, arrowprops=dict(arrowstyle='-', lw=.5), bbox=dict(boxstyle='square,pad=.1', fc='w', ec='none'))
    c = fig.colorbar(im, cax=cb, extend='min'); c.set_ticks([1e-4, 1e-3, 1e-2, 1e-1, .3]); c.set_ticklabels(['$0.0001$', '$0.001$', '$0.01$', '$0.1$', '$0.3$']); c.ax.tick_params(labelsize=7, length=2); c.ax.minorticks_off(); c.outline.set_linewidth(.5)
    c.set_label('share not certified', fontsize=7, labelpad=2)
    # slices
    B = np.load(os.path.join(DER, 'cover_boxes.npz')); lo, hi, pas = B['lo'], B['hi'], B['pas']
    for a, (nm, g0, t0), lab in zip(S, SLICES, 'de'):
        k = (lo[:, 0] < g0) & (g0 < hi[:, 0]) & (lo[:, 3] < t0) & (t0 < hi[:, 3])
        rr = np.linspace(.1, .9, 400); top = np.clip(rr/(1-t0), .1, .9)
        a.fill_between(rr, .1, top, color=UNC, lw=0, zorder=0)                                      # admissible: red unless a box covers it
        rects = [Rectangle((lo[q, 1], lo[q, 2]), hi[q, 1]-lo[q, 1], hi[q, 2]-lo[q, 2]) for q in np.where(k)[0]]
        w = np.minimum(hi[k, 1]-lo[k, 1], hi[k, 2]-lo[k, 2]); fc = [PASSC[p] for p in pas[k]]
        a.add_collection(PatchCollection(rects, facecolors=fc, edgecolors=fc, linewidths=.15, zorder=1))
        a.fill_between(rr, top, .9, color='#F2F2F2', zorder=2, lw=0); a.fill_between(rr, top, .9, fc='none', ec='#B5B5B5', hatch='////', lw=0, zorder=2.1)
        a.plot(rr, rr/(1-t0), color='#666666', lw=.7, zorder=3)
        a.set_xlim(.1, .9); a.set_ylim(.1, .9); a.set_aspect('equal'); a.set_xlabel('$\\rho$', labelpad=1); a.set_ylabel('$\\eta$', rotation=0, va='center'); a.yaxis.set_label_coords(-.21, .5)
        a.set_xticks([.1, .3, .5, .7, .9]); a.set_yticks([.1, .3, .5, .7, .9]); a.tick_params(labelsize=7.5, length=2.5, pad=2); frame(a)
        a.set_title('(%s) slice %s: $\\gamma\\approx%.3f$, $\\tau\\approx%.3f$' % (lab, nm, g0, t0), pad=4, fontsize=8)
        gi = int((g0 - .1)/Hc[0]); ti = int((t0 - .1)/Hc[3]); us = float(U[gi, :, :, ti].sum()/adm[:, :, ti].sum())
        info['slice %s: boxes drawn, uncertified share of its admissible area' % nm] = (int(k.sum()), round(us, 4))
        a.text(.13, .87, 'not admissible', fontsize=7.5, ha='left', va='top', bbox=dict(boxstyle='square,pad=.15', fc='#F2F2F2', ec='none'), zorder=4)
    fig.legend(handles=[Patch(fc=c_, ec='none', label=l) for c_, l in zip(PASSC, ['first run', 'pass 1', 'pass 2', 'pass 3', 'pass 4', 'pass 5'])] + [Patch(fc=UNC, ec='none', label='not certified')],
               loc='center left', bbox_to_anchor=(.835, .245), fontsize=7.5, handlelength=1.1, labelspacing=.45, borderaxespad=0, handletextpad=.5)
    F.save(fig, 'uncert.pdf'); return info

# ---------------------------------------------------------------- main paper, Section 10: the delay over the whole square
KAP, BB, ZB, HCUT = 115.3844618, 2.0737316751, 0.4797593009364421, 0.5500000352
DCM = LinearSegmentedColormap.from_list('delay', [(0, '#F4A261'), (.08, '#FBD9B5'), (.5, '#FFFFFF'), (.92, '#9EC5E8'), (1, '#1F5F9E')])
def fig_delaymap():
    d = dict(np.load(os.path.join(DER, 'delay_map.npz'))); d2 = np.load(os.path.join(DER, 'delay_map2.npz')); assert np.allclose(d2['v'], d['v']); d.update({k: d2[k] for k in d2.files if k != 'v'}); v = d['v']; info = {}
    sig, Cs = F.touch_values(); M0 = Model('power', .25, .5, 1., .35, C=Cs); X, Y = F.curve(M0, sig, off=1e-3)
    fig = plt.figure(figsize=(W, 4.05)); E = [1e-2, 1e-3, 1e-4]
    A = [fig.add_axes([.08 + .28*k, .6, .245, .245*W/4.05]) for k in range(3)]; cb = fig.add_axes([.08 + .28*2 + .255, .6, .011, .245*W/4.05])
    norm = mpl.colors.Normalize(0, KAP)
    for a, e, lab in zip(A, E, 'abc'):
        Z = d['eps_%g' % e]; im = a.imshow(Z, origin='lower', extent=[v[0], v[-1], v[0], v[-1]], cmap=DCM, norm=norm, interpolation='none')   # 'none': the PDF holds the raw 161 x 161 grid, one square per start
        a.plot(X, Y, color=RED, lw=1.1, zorder=3); F.touch(a, sig, ms=4)
        a.set_xlim(v[0], v[-1]); a.set_ylim(v[0], v[-1]); a.set_xticks([.1, .5, .9]); a.set_yticks([.1, .5, .9]); a.tick_params(labelsize=7.5, length=2.5, pad=2); frame(a)
        a.set_xlabel('$p_1$', labelpad=1); a.set_title('(%s) $\\varepsilon=10^{%d}$' % (lab, round(math.log10(e))), pad=4, fontsize=9)
        if lab == 'a': a.set_ylabel('$p_2$', labelpad=1)
        else: a.set_yticklabels([])
        info['(%s) min, max' % lab] = (round(float(Z.min()), 3), round(float(Z.max()), 3))
        i = np.searchsorted(v, .3); j = np.searchsorted(v, .7); info['(%s) value at (0.3,0.3), (0.7,0.7), (0.3,0.7)' % lab] = (round(float(Z[i, i]), 3), round(float(Z[j, j]), 3), round(float(Z[j, i]), 3))
    c = fig.colorbar(im, cax=cb, extend='max'); c.set_ticks([0, KAP/2, KAP]); c.set_ticklabels(['$0$', '$\\kappa^*/2$', '$\\kappa^*$']); c.ax.tick_params(labelsize=7.5, length=2); c.outline.set_linewidth(.5)
    c.set_label('$\\sqrt\\varepsilon\\,T_\\varepsilon$', fontsize=8.5, labelpad=2)
    # (d) the cut through the boundary
    q = np.load(os.path.join(DER, 'delay_cut.npz')); xs = q['x']; cnu = float(np.median(q['nu'][:5]/np.abs(q['nu_d'][:5]))); info['nu / |d| for small d'] = round(cnu, 4)
    b = fig.add_axes([.135, .1, .53, .345]); ls = ['-', (0, (5, 2)), (0, (3, 1.5)), (0, (1, 1.2)), (0, (6, 1.5, 1, 1.5))]; gr = ['#C9C9C9', '#A0A0A0', '#6E6E6E', '#3D3D3D', '#000000']
    for k, e in enumerate(q['eps']):
        b.plot(xs, q['eps_%g' % e], color=gr[k], lw=.9, ls=['-', (0, (5, 1.5)), (0, (2, 1)), (0, (6, 1.5, 1, 1.5)), (0, (1, 1))][k], marker='osD^v'[k], ms=2.4, mfc='w', mew=.6, markevery=max(1, len(xs)//14), label='$\\varepsilon=10^{%d}$' % round(math.log10(e)), zorder=3)
    xx = np.linspace(xs[0], xs[-1], 400); pr = KAP/math.pi*(math.pi/2 + np.arctan(-cnu*math.sqrt(BB)*xx))
    b.plot(xx, pr, color=BLUE, lw=1.0, ls=(0, (4, 2)), zorder=6, label='heuristic\n(arctan formula)')
    for yv in (0, KAP/2, KAP): b.axhline(yv, color='#BBBBBB', lw=.5, zorder=0)
    b.axvline(0, color='#BBBBBB', lw=.5, zorder=0)
    b.set_xlim(xs[0], xs[-1]); b.set_ylim(-4, 128); b.set_yticks([0, KAP/2, KAP]); b.set_yticklabels(['$0$', '$\\kappa^*/2$', '$\\kappa^*$']); b.tick_params(labelsize=7.5, length=2.5, pad=2)
    b.set_xlabel('$d/\\sqrt\\varepsilon$, for the start $(0.4102285,\\,h+d)$', labelpad=1); b.set_ylabel('$\\sqrt\\varepsilon\\,T_\\varepsilon$'); b.yaxis.set_label_coords(-.14, .5)
    b.set_title('(d) a cut across the boundary (numerical)', pad=4, fontsize=9)
    b.text(-7.7, 86, 'start below\nthe boundary', fontsize=7.5, va='top'); b.text(7.7, 22, 'start above', fontsize=7.5, ha='right', va='bottom')
    b.legend(loc='center left', bbox_to_anchor=(1.03, .5), fontsize=7.5, handlelength=2.4, labelspacing=.35, borderaxespad=0)
    for e in q['eps']:
        y = q['eps_%g' % e]; i0 = int(np.argmin(np.abs(xs))); info['(d) eps=%g: value at d=0, x=-8, x=+8' % e] = (round(float(y[i0]), 3), round(float(y[0]), 3), round(float(y[-1]), 3))
        info['(d) eps=%g: max |computed - prediction|' % e] = round(float(np.abs(y - KAP/math.pi*(math.pi/2 + np.arctan(-cnu*math.sqrt(BB)*xs))).max()), 3)
    F.save(fig, 'delaymap.pdf'); return info

# ---------------------------------------------------------------- supplement: a 3D view of the uncertified set
def fig_voxels():
    from mpl_toolkits.mplot3d import Axes3D  # noqa: F401
    d = np.load(os.path.join(DER, 'cover_grid.npz')); G, adm = d['G'], d['adm']; info = {}; k = 4; n = N//k
    fig = plt.figure(figsize=(W, 2.95))
    for j, (nm, g0, t0) in enumerate(SLICES):
        gi = int((g0 - .1)/Hc[0]); U = (G[gi] == 255)*adm                       # (rho, eta, tau) at this gamma cell
        Ub = U.reshape(n, k, n, k, n, k).sum((1, 3, 5)); Ab = adm.reshape(n, k, n, k, n, k).sum((1, 3, 5))
        sh = np.where(Ab > 0, Ub/np.where(Ab > 0, Ab, 1), 0); fill = sh > .02
        info['%s: gamma=%.4f, voxels (of %d) with >2%% uncertified; uncertified share at this gamma' % (nm, g0, n**3)] = (int(fill.sum()), round(float(U.sum()/adm.sum()), 4))
        a = fig.add_axes([.03 + .49*j, .13, .45, .78], projection='3d')
        col = np.zeros(fill.shape + (4,)); rgb = mpl.colors.to_rgb(UNC); col[..., :3] = rgb; col[..., 3] = np.clip(.25 + .75*sh, 0, 1)
        r = np.linspace(.1, .9, n+1); e = np.linspace(.1, .9, n+1); t = np.linspace(.1, .5, n+1); RR, EE, TT = np.meshgrid(r, e, t, indexing='ij')
        a.voxels(RR, EE, TT, fill, facecolors=col, edgecolor=(.5, .08, .04, .35), linewidth=.12, shade=True, lightsource=mpl.colors.LightSource(300, 60))
        uu, tt = np.meshgrid(np.linspace(0, 1, 30), np.linspace(.1, .5, 30)); ee = .1/(1-tt) + uu*(.9 - .1/(1-tt)); rr = (1-tt)*ee
        a.plot_surface(rr, ee, tt, color='#7A7A7A', alpha=.16, lw=0, shade=False); a.plot((1-np.linspace(.1, .5, 20))*.9, .9 + 0*np.linspace(.1, .5, 20), np.linspace(.1, .5, 20), color='#777777', lw=.6)
        a.set_xlim(.1, .9); a.set_ylim(.1, .9); a.set_zlim(.1, .5); a.set_box_aspect((1, 1, .6)); a.view_init(elev=24, azim=-62 if j == 0 else -128)
        a.set_xlabel('$\\rho$', labelpad=-6); a.set_ylabel('$\\eta$', labelpad=-6); a.text2D(.985 if j == 0 else -.035, .66 if j == 0 else .6, '$\\tau$', transform=a.transAxes, fontsize=9, ha='center')
        a.set_xticks([.1, .5, .9]); a.set_yticks([.1, .5, .9]); a.set_zticks([.1, .3, .5]); a.tick_params(labelsize=7, pad=-2)
        a.set_yticklabels(['', '0.5', '0.9']) if j == 0 else a.set_xticklabels(['', '0.5', '0.9'])
        if j == 1: a.set_zticklabels(['', '0.3', '0.5'])
        for ax_ in (a.xaxis, a.yaxis, a.zaxis): ax_.pane.set_facecolor((1, 1, 1, 0)); ax_.pane.set_edgecolor('#BBBBBB'); ax_._axinfo['grid']['linewidth'] = .3
        a.set_title(('(a) $\\gamma\\approx%.3f$: the part at large $\\tau$ and $\\eta$', '(b) $\\gamma\\approx%.3f$: the part at small $\\eta$')[j] % g0, fontsize=8.5, pad=0, y=1.0)
    fig.text(.5, .01, 'red cells: more than 2\\% of the admissible volume not certified (darker: more)\ngrey surface: $\\rho=(1-\\tau)\\eta$; the admissible side has larger $\\rho$', ha='center', va='bottom', fontsize=7.5)
    fig.savefig(os.path.join(EXTRA, 'voxels.pdf'), metadata={'CreationDate': None, 'ModDate': None}); fig.savefig(os.path.join(EXTRA, 'voxels.png'), dpi=375, metadata={'Software': None}); plt.close(fig); return info

# ---------------------------------------------------------------- main paper, Section 2: a map of the regimes
def Rcurve(gm, rho, eta, tau, z):
    M = Model('power', gm, rho, eta, tau, C=0.); return np.array([-M.D(v)/(gm*rho**gm*v**(2*gm)) for v in z])
def thumb(fig, rect, gm, rho, eta, tau, C, nm, stop=14.):
    """A small basin picture at (tau, C).  Boundary traced backward from the saddle as in figures_basins.curve, and checked by
    figures_basins.check_boundary; shading below the curve = basin of the lower limit point."""
    q = fig.add_axes(rect); M = Model('power', gm, rho, eta, tau, C=C); z = F.zeros(M)
    sad = [v for v in z if M.D(v - 1e-6) < 0 < M.D(v + 1e-6)]; assert len(sad) == 1, (tau, C, z); s0 = sad[0]
    X, Y = F.curve(M, s0, stop=stop); e0 = float(X[0]); xx = np.r_[0, e0, X, 1, 1]; yy = np.r_[1, 1, Y, e0, 0]
    n = F.check_boundary(M, s0, xx, yy, n=12)
    q.fill_between(xx, 0, yy, color=LOW, lw=0); q.fill_between(xx, yy, 1, color=UP, lw=0); q.plot(X, Y, color=RED, lw=1.1)
    q.plot([0, 1], [0, 1], color=BLUE, lw=.6); F.saddle(q, s0, ms=3.4, mew=.7)
    for v in z:
        if v != s0: F.sink(q, v, ms=3.4, mew=.6)
    for c in (0., 1.):
        if M.D(c + (1e-6 if c == 0 else -1e-6))*(1 if c == 0 else -1) < 0: F.sink(q, c, ms=3.4, mew=.6)
    if e0 > 1e-3: F.edgept(q, e0, 1, ms=3.4, mew=.6); F.edgept(q, 1, e0, ms=3.4, mew=.6)
    q.set_xlim(0, 1); q.set_ylim(0, 1); q.set_aspect('equal'); q.set_xticks([]); q.set_yticks([]); frame(q)
    q.set_title(nm, fontsize=8, pad=3)
    return dict(saddle=round(s0, 4), start=round(e0, 5), tested=n)
def marker(a, x, y, k, dx=0, dy=0):
    a.text(x + dx, y + dy, k, fontsize=7, ha='center', va='center', zorder=8, bbox=dict(boxstyle='circle,pad=.15', fc='w', ec=INK, lw=.6))
def fig_regimes():
    REP = '#E2DAEE'   # (a) below the dashed curve: (1,1) repels along the diagonal (not a basin colour)
    info = {}; tt = np.linspace(0, .5, 201); z = np.r_[np.logspace(-9, -1, 120), np.linspace(.1, .99, 600), 1 - np.logspace(-2, -9, 120)]
    fig = plt.figure(figsize=(W, 4.8)); a = fig.add_axes([.085, .475, .375, .47]); b = fig.add_axes([.595, .475, .375, .47])
    # (a) the running example
    R = np.array([Rcurve(.25, .5, 1., t, z) for t in tt]); Rmax = R.max(1); R1 = R[:, -1]; info['(a) max R at tau = 0, .35, .5'] = (round(Rmax[0], 4), round(Rmax[140], 5), round(Rmax[-1], 4))
    top = 1.15
    a.fill_between(tt, Rmax, top, color=UP, lw=0); a.fill_between(tt, np.maximum(R1, 0), Rmax, color=MID, lw=0); a.fill_between(tt, 0, np.maximum(R1, 0), color=REP, lw=0)
    a.plot(tt, Rmax, color=INK, lw=1.1); a.plot(tt, R1, color=INK, lw=.8, ls=(0, (4, 2)))
    a.set_xlim(0, .5); a.set_ylim(0, top); a.set_xlabel('sharing $\\tau$', labelpad=1); a.set_ylabel('payoff coefficient $C$', labelpad=2)
    a.set_title('(a) $\\gamma=\\frac14$, $\\rho=\\frac12$, $\\eta=1$', pad=5, fontsize=9)
    for t in (.32, .36, .40, .44): a.plot([t], [.4], 'o', ms=2.6, mfc=INK, mec=INK, zorder=5)
    a.plot([.32, .44], [.4, .4], color=INK, lw=.7, zorder=4); marker(a, .305, .4, 'F', dx=-.035)
    sig, Cs = F.touch_values(); a.plot([.35], [Cs], 's', ms=4, mfc='w', mec=INK, mew=.9, zorder=6); marker(a, .35, Cs, 'T', dx=.035, dy=.06)
    a.plot([.4], [.3], 'x', ms=4.2, mec=INK, mew=1.1, zorder=6); marker(a, .4, .3, '1', dx=.03, dy=-.045)
    F.label(a, .345, 1.075, 'every start $\\to(1,1)$', bg=UP, fontsize=7.5)
    F.label(a, .14, .30, '$(1,1)$ repels\nalong the diagonal', bg=REP, fontsize=7.5)
    a.text(.115, 1.005, '$C=\\max_z R_\\tau$', fontsize=7.5, rotation=-25, ha='center', va='center'); a.text(.165, .535, '$C=R_\\tau(1)$', fontsize=7.5, ha='center', va='center', rotation=-46, bbox=dict(boxstyle='square,pad=.05', fc=REP, ec='none'))
    def zero_counts(R, Cs, region):
        """Interior zeros of D = sign changes of C - R_tau(z) on the z grid, counted per region on a grid of (tau, C); points within 1e-6
        of a region boundary are left out (on a boundary the count is not defined)."""
        out = {}
        for i, t in enumerate(tt):
            for C in Cs:
                g = region(i, t, C)
                if g is None: out['on a boundary (left out)'] = out.get('on a boundary (left out)', 0) + 1; continue
                n = int((np.diff(np.sign(C - R[i])) != 0).sum()); out.setdefault(g, {}); out[g][n] = out[g].get(n, 0) + 1
        return out
    def reg_a(i, t, C):
        e = [abs(C - Rmax[i]), abs(C - R1[i])]
        if min(e) < 1e-6: return None
        return 'above the max curve' if C > Rmax[i] else 'grey wedge' if C > R1[i] else 'below the dashed curve'
    za = zero_counts(R, np.linspace(.005, 1.145, 229), reg_a); info['(a) zero counts {region: {zeros: points}}, 201 tau x 229 C'] = za
    tri = [(round(float(t), 4), round(float(C), 4)) for i, t in enumerate(tt) for C in np.linspace(.005, 1.145, 229) if reg_a(i, t, C) == 'below the dashed curve' and (np.diff(np.sign(C - R[i])) != 0).sum() == 3]
    info['(a) points with three zeros: tau range, largest distance below the dashed curve'] = (min(t for t, _ in tri), max(t for t, _ in tri), round(max(float(np.interp(t, tt, R1)) - C for t, C in tri), 4))
    assert set(za['above the max curve']) == {0} and set(za['grey wedge']) == {2} and set(za['below the dashed curve']) == {1, 3}
    # (b) the parameters of the C < 0 figure
    R = np.array([Rcurve(.5, .6, .3, t, z) for t in tt]); R0 = R.max(1); R1 = R[:, -1]; lowC = (1-tt)*.3/.6 - 1
    info['(b) max |R(1-) - ((1-tau) eta/rho - 1)|'] = float(np.abs(R1 - lowC).max()); info['(b) R(0+) range'] = (round(float(R0.min()), 4), round(float(R0.max()), 4))
    info['(b) max over tau of [max_z R - R at z = 1e-9] (0 means the max is at the left end)'] = float((R.max(1) - R[:, 0]).max())
    bot, top = -.95, 1.45
    b.fill_between(tt, R0, top, color=UP, lw=0); b.fill_between(tt, 0, R0, color=MID, lw=0); b.fill_between(tt, -tt, 0, color='#DCE6DD', lw=0)
    b.fill_between(tt, lowC, -tt, color='#ECE3A6', lw=0); b.fill_between(tt, bot, lowC, color=LOW, lw=0)
    b.plot(tt, R0, color=INK, lw=1.1); b.plot(tt, 0*tt, color=INK, lw=.8); b.plot(tt, -tt, color=INK, lw=.8); b.plot(tt, lowC, color=INK, lw=.8, ls=(0, (4, 2)))
    def reg_b(i, t, C):
        lc = (1 - t)*.3/.6 - 1; e = [abs(C - R0[i]), abs(C), abs(C + t), abs(C - lc)]
        if min(e) < 1e-6: return None
        return 'above the max curve' if C > R0[i] else 'C > 0' if C > 0 else 'cusps' if C > -t else 'edge endpoint' if C > lc else 'below the dashed line'
    zb = zero_counts(R, np.linspace(-.945, 1.445, 240), reg_b); info['(b) zero counts {region: {zeros: points}}, 201 tau x 240 C'] = zb
    assert set(zb['above the max curve']) == {0} and set(zb['below the dashed line']) == {0} and all(set(zb[k]) == {1} for k in ('C > 0', 'cusps', 'edge endpoint'))
    b.set_xlim(0, .5); b.set_ylim(bot, top); b.set_xlabel('sharing $\\tau$', labelpad=1); b.set_ylabel('payoff coefficient $C$', labelpad=2)
    b.set_title('(b) $\\gamma=\\frac12$, $\\rho=\\frac35$, $\\eta=\\frac3{10}$', pad=5, fontsize=9)
    F.label(b, .25, 1.33, 'every start $\\to(1,1)$', bg=UP, fontsize=7.5); F.label(b, .25, .82, 'one curve, corner to corner', bg=MID, fontsize=7.5)
    F.label(b, .43, -.15, 'cusps', bg='#DCE6DD', fontsize=7.5); F.label(b, .32, -.47, 'edge endpoint', bg='#ECE3A6', fontsize=7.5); F.label(b, .25, -.86, 'every start $\\to(0,0)$', bg=LOW, fontsize=7.5)
    b.text(.012, .03, '$C=0$', fontsize=7, ha='left', va='bottom'); ang = math.degrees(math.atan2(-.1*b.bbox.height/(top - bot), .1*b.bbox.width/.5)); b.text(.40, -.395, '$C=-\\tau$', fontsize=7, ha='center', va='bottom', rotation=ang, rotation_mode='anchor')
    for (t, c_, k, dx, dy) in ((.3, .5, '2', -.035, .07), (.3, -.1, '3', .042, -.035), (.1, -.2, '4', 0, -.1)):
        b.plot([t], [c_], 'x', ms=4.2, mec=INK, mew=1.1, zorder=6); marker(b, t, c_, k, dx=dx, dy=dy)
    fig.legend(handles=[Line2D([], [], color=INK, lw=1.1, label='$C=\\max_z R_\\tau(z)$'), Line2D([], [], color=INK, lw=.8, ls=(0, (4, 2)), label='$C=R_\\tau(1)=(1-\\tau)\\eta/\\rho-1$'),
                        Patch(fc=MID, ec='none', label='grey: trap and saddle in (a);\none curve, corner to corner, in (b)'), Patch(fc=REP, ec='none', label='(a): $(1,1)$ repels along the diagonal'), Line2D([], [], ls='', marker='D', mfc=AMBER, mec=INK, mew=.7, ms=4.2, label='edge point $(q^*,1)$ or $(1,q^*)$ in thumbnail 4')],
               loc='lower center', ncol=2, bbox_to_anchor=(.5, .285), handlelength=2.0, columnspacing=1.2, fontsize=7, labelspacing=.3)
    # thumbnails at the numbered points
    T = [((.25, .5, 1., .4, .3), '1: $\\tau=0.4$, $C=0.3$'), ((.5, .6, .3, .3, .5), '2: $\\tau=0.3$, $C=0.5$'), ((.5, .6, .3, .3, -.1), '3: $\\tau=0.3$, $C=-0.1$'), ((.5, .6, .3, .1, -.2), '4: $\\tau=0.1$, $C=-0.2$')]
    for k, (p, nm) in enumerate(T):
        info['thumbnail %d' % (k+1)] = thumb(fig, [.075 + .235*k, .02, .16, .16*W/4.8], *p, nm)
    assert abs(info['thumbnail 4']['start'] - .02532) < 1e-4   # q* quoted in the caption
    F.save(fig, 'regimes.pdf'); return info

# ---------------------------------------------------------------- main paper, Section 6.4: which proofs cite which results
# Edges: an arrow A -> B means that the proof of B cites A.  They were read off the LaTeX source by scanning every proof for
# \cref/\ref to the results below (deps_scan() repeats the scan and the figure fails if it disagrees).  Support levels follow
# Table tab:evidence.  Result numbers are read from manuscript_iop/main.aux and checked against the SIAM build.
DEPN = {'prop:squares': 'squares in\nthe basins', 'thm:genbasins': 'exact basins', 'prop:edgeallC': 'edge\nincentive', 'prop:edgeend': 'no start where\n$g$ turns negative',
        'lem:corners': 'draining\ncorners', 'thm:cross': 'the cross is\nenough', 'thm:ranges': 'the cross\ncondition holds', 'thm:touch': 'a touch point', 'cor:onecurve': 'at most\none curve',
        'thm:incentive': 'sharing raises\nincentives', 'thm:sharingbasins': 'more sharing,\npaths move up', 'thm:sharingnocoop': 'no shrinking,\nany $\\tau$', 'thm:stripstart': 'strip $\\Rightarrow$\nedge point',
        'thm:E1': 'edge point,\ncooperative', 'thm:negC': 'edge point,\n$C<-\\tau$', 'cor:negCexample': 'example,\n$C<-\\tau$', 'cor:Czero': 'the case\n$C=0$',
        'thm:negCuniform': 'explicit,\n$C<-\\tau$', 'lem:cusps': 'drained\ncusps', 'cor:cusps': 'example,\n$-\\tau<C<0$', 'thm:miduniform': 'explicit,\n$-\\tau<C<0$',
        'prop:Kcstar': 'second lever', 'prop:Kcfull': 'whole\nbrackets', 'lem:Cfree': '$C$-free\nconditions', 'thm:cover': 'cover of\na box', 'thm:negCstripcusp': 'strip and\ncusp',
        'thm:worst': 'diagonal is\nthe worst', 'thm:dichotomy': 'full delay\nor none', 'thm:halfdelay': 'half delay'}
COMP = {'thm:ranges', 'thm:touch', 'cor:onecurve', 'thm:cover'}; SMALL = {'thm:E1', 'cor:negCexample', 'cor:cusps'}; AIONLY = {'thm:halfdelay', 'thm:sharingnocoop', 'cor:Czero'}
TOPIC = {k: 0 for k in ('prop:squares', 'thm:genbasins', 'prop:edgeend', 'lem:corners', 'thm:cross', 'thm:ranges', 'thm:touch', 'cor:onecurve')}
TOPIC.update({k: 1 for k in ('thm:incentive', 'thm:sharingbasins', 'thm:sharingnocoop')}); TOPIC.update({k: 3 for k in ('thm:worst', 'thm:dichotomy', 'thm:halfdelay')})
def deps_scan():
    import re
    R = os.path.join(HERE, '..', '..'); main = open(os.path.join(R, 'manuscript', 'NONLINEARITY_MANUSCRIPT.tex')).read().replace('\\input{sections_new}', open(os.path.join(R, 'manuscript', 'sections_new.tex')).read())
    sup = open(os.path.join(R, 'supplement', 'supplement.tex')).read().replace('M-', '')
    def proofs(txt):
        out = {}; items = [(m.start(), m.group(2)) for m in re.finditer(r'\\begin\{(theorem|corollary|proposition|lemma)\}(?:\[[^\]]*\])?\s*\\label\{([^}]*)\}', txt)]
        for k, (pos, lab) in enumerate(items):
            seg = txt[pos:items[k+1][0] if k+1 < len(items) else len(txt)]; pm = re.search(r'\\begin\{proof\}(?!\[)(.*?)\\end\{proof\}', seg, re.S)
            if pm: out.setdefault(lab, []).append(pm.group(1))
        for m in re.finditer(r'\\begin\{proof\}\[Proof of (?:\\cref\{|Theorem~\\ref\{|Lemma~\\ref\{)([^}]*)\}\](.*?)\\end\{proof\}', txt, re.S): out.setdefault(m.group(1), []).append(m.group(2))
        return out
    P = proofs(main); S = proofs(sup); E = set()
    for n in DEPN:
        assert n in P or n in S, 'no proof found for ' + n
        for r in re.findall(r'\\(?:cref|Cref|ref)\{([^}]*)\}', ' '.join(P.get(n, []) + S.get(n, []))):
            for x in r.split(','):
                x = x.strip().replace('M-', '')
                if x in DEPN and x != n: E.add((x, n))
    return sorted(E)
def numbers():
    import re
    R = os.path.join(HERE, '..', '..'); num = {}
    for f in ('manuscript_iop/main.aux', 'manuscript/NONLINEARITY_MANUSCRIPT.aux'):
        t = open(os.path.join(R, f)).read(); d = {k: re.search(r'\\newlabel\{%s\}\{\{([^}]*)\}' % re.escape(k), t).group(1) for k in DEPN}
        if num: assert num == d, 'the two builds number the results differently'
        num = d
    return num
FOUND = {'prop:squares': ('o', 'squares in\nthe basins'), 'thm:genbasins': ('s', 'exact\nbasins'), 'prop:edgeallC': ('^', 'edge\nincentive'), 'prop:edgeend': ('D', 'no start\nwhere $g<0$')}
SHORT = {'lem:corners': 'draining\ncorners', 'thm:cross': 'the cross\nsuffices', 'thm:ranges': 'cross\ncondition', 'thm:touch': 'touch\npoint',
         'cor:onecurve': 'at most\none curve', 'thm:incentive': 'incentive\nrises', 'thm:sharingbasins': 'paths\nmove up', 'thm:sharingnocoop': 'basin grows,\nany $\\tau$', 'thm:stripstart': 'strip $\\Rightarrow$\nedge point',
         'thm:E1': 'cooperative\nedge point', 'thm:negC': 'edge point,\n$C{<}{-\\tau}$', 'cor:negCexample': 'example,\n$C{<}{-\\tau}$', 'cor:Czero': 'the case\n$C=0$',
         'thm:negCuniform': 'explicit,\n$C{<}{-\\tau}$', 'lem:cusps': 'drained\ncusps', 'cor:cusps': 'example,\n$-\\tau{<}C{<}0$', 'thm:miduniform': 'explicit,\n$-\\tau{<}C{<}0$',
         'prop:Kcstar': 'second\nlever', 'prop:Kcfull': 'whole\nbrackets', 'lem:Cfree': '$C$-free\nconditions', 'thm:cover': 'cover of\na box', 'thm:negCstripcusp': 'strip and\ncusp',
         'thm:worst': 'diagonal is\nthe worst', 'thm:dichotomy': 'full delay\nor none', 'thm:halfdelay': 'half\ndelay'}
LANES = [('Basins and the cross', ['lem:corners', 'thm:cross', 'thm:ranges', 'thm:touch', 'cor:onecurve']), ('Sharing', ['thm:incentive', 'thm:sharingbasins', 'thm:sharingnocoop']),
         ('Edge endpoints and $C<0$', ['thm:stripstart', 'lem:Cfree', 'thm:E1', 'thm:negC', 'cor:Czero', 'cor:negCexample', 'thm:negCuniform', 'lem:cusps', 'thm:miduniform', 'cor:cusps',
                                     'prop:Kcstar', 'prop:Kcfull', 'thm:negCstripcusp', 'thm:cover']), ('Delay after the trap vanishes', ['thm:worst', 'thm:dichotomy', 'thm:halfdelay'])]
# Hand layout: (column, row) in each lane, so that every arrow either joins neighbouring boxes or is routed around the boxes.
LAYOUT = [('Basins and the cross', 1.0, {'lem:corners': (0, 1), 'thm:cross': (1, 0), 'thm:ranges': (2, 0), 'thm:touch': (2, 1), 'cor:onecurve': (3, 0)}),
          ('Sharing', 1.0, {'thm:incentive': (0, 0), 'thm:sharingbasins': (1, 0), 'thm:sharingnocoop': (1, 1)}),
          ('Edge endpoints and $C<0$', 1.35, {'thm:E1': (0, 0), 'cor:negCexample': (1, 0), 'lem:cusps': (2, 0), 'cor:cusps': (3, 0),
                                           'thm:stripstart': (0, 1), 'thm:negC': (1, 1), 'thm:negCuniform': (2, 1), 'thm:miduniform': (3, 1), 'prop:Kcstar': (4, 1),
                                           'prop:Kcfull': (5, 1), 'thm:cover': (6, 1), 'cor:Czero': (0, 2), 'thm:negCstripcusp': (5, 2), 'lem:Cfree': (6, 2)}),
          ('Delay after the trap vanishes', 1.0, {'thm:worst': (0, .5), 'thm:dichotomy': (1, 0), 'thm:halfdelay': (1, 1)})]
def fig_depgraph():
    from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
    E = deps_scan(); num = numbers(); info = dict(edges=len(E), nodes=len(DEPN))
    placed = [n for _, _, d in LAYOUT for n in d]
    assert set(SHORT) | set(FOUND) == set(DEPN) and sorted(placed) == sorted(SHORT) and sorted(sum((l for _, l in LANES), [])) == sorted(SHORT)
    Ein = [(a_, b_) for a_, b_ in E if a_ not in FOUND]; badges = {n: [f for f in FOUND if (f, n) in E] for n in SHORT}
    info['edges drawn'] = len(Ein); info['edges shown as marks'] = sum(len(v) for v in badges.values()) + sum(1 for f in FOUND for g in FOUND if (g, f) in E)
    X0, DX = .6, 1.1; xy = {}; y = 0.; bands = []; lane_rs = {}
    for title, rs, d in LAYOUT:
        rows = max(r for _, r in d.values())
        if title == 'Sharing':   # beside the first lane, which leaves its right half empty
            top = bands[-1][1]; c0 = 4.5; x0b, x1b = X0 + DX*c0 - .6, 7.85; bands[-1] = bands[-1][:3] + (.08, x0b - .15)
        else: top = y; c0 = 0; x0b, x1b = .08, 7.85
        for n, (c, r) in d.items(): xy[n] = (X0 + DX*(c + c0), -(top + rs*r)); lane_rs[n] = rs
        bands.append((title, top, rows*rs, x0b, x1b))
        if title != 'Sharing': y += rows*rs + 1.35
    ymin = -(y - 1.35) - .5; span = 1.76 - ymin; H = .06 + span*.498 + .06   # same vertical scale as the old 6 in layout
    fig = plt.figure(figsize=(W, H)); a = fig.add_axes([.005, .06/H, .99, span*.498/H]); a.set_xlim(-.05, 7.85); a.set_ylim(ymin - .1, 1.66); a.axis('off')
    bw, bh = .95, .8; GREY = '#6F6F6F'
    for t_, top, h, x0b, x1b in bands:
        a.add_patch(Rectangle((x0b, -(top + h) - .52), x1b - x0b, h + 1.04, fc='#F7F7F7', ec='none', zorder=0))
        a.text(x0b + .04, -top + .45, t_, fontsize=7.2, style='italic', ha='left', va='bottom', color='#555555', zorder=1)
    fx = dict(zip(sorted(FOUND, key=lambda f: tuple(int(v) for v in num[f].split('.'))), (1.45, 2.85, 4.25, 5.65)))   # numerical order
    info['foundations, left to right'] = [num[f] for f in sorted(fx, key=fx.get)]
    a.text(.02, 1.15, 'cited by\nmany proofs:', fontsize=7.2, style='italic', ha='left', va='center', color='#555555')
    HAND, SMALLC, COMPC = '#D3E4F5', '#C9E7B8', '#F6D9A8'
    col = lambda n: (COMPC if n in COMP else SMALLC if n in SMALL else HAND)
    kind = lambda n: {'thm': 'Thm', 'cor': 'Cor', 'pro': 'Prop', 'lem': 'Lem'}[n[:3]]
    def box(n, x, y, w=bw, label=None):
        ls = (0, (3, 1.5)) if n in AIONLY else '-'
        a.add_patch(FancyBboxPatch((x - w/2, y - bh/2), w, bh, boxstyle='round,pad=0,rounding_size=.07', fc=col(n), ec=INK, lw=.7, ls=ls, zorder=3))
        a.text(x - (.06 if n in FOUND else 0), y + .19, '\\textbf{%s %s}%s' % (kind(n), num[n], '$^\\dagger$' if n == 'prop:Kcfull' else ''), fontsize=7.3, ha='center', va='center', zorder=4)
        a.text(x, y - .12, label or SHORT[n], fontsize=7, ha='center', va='center', zorder=4, linespacing=.88)
    for f, (m, lab) in FOUND.items():
        x = fx[f] + .55; box(f, x, 1.15, w=1.2, label=lab); a.plot([x + .5], [1.15 + .19], m, ms=3.4, mfc=INK, mec=INK, zorder=5)
        for k, g in enumerate([g for g in FOUND if (g, f) in E]): a.plot([x + .12*k], [1.15 - bh/2 - .1], FOUND[g][0], ms=2.9, mfc=INK, mec=INK, zorder=5, clip_on=False)
    def arrow(pts, hop=False):
        pts = [tuple(p_) for p_ in pts]
        z = 2.6 if hop else 2   # hop: a white underlay breaks the lines this arrow crosses
        if hop: a.plot([p_[0] for p_ in pts], [p_[1] for p_ in pts], color='#F7F7F7', lw=3.2, zorder=2.5, solid_capstyle='butt')
        if len(pts) > 2: a.plot([p_[0] for p_ in pts[:-1]], [p_[1] for p_ in pts[:-1]], color=GREY, lw=.6, zorder=z, solid_joinstyle='miter', solid_capstyle='butt')
        a.add_patch(FancyArrowPatch(pts[-2], pts[-1], arrowstyle='-|>', mutation_scale=6.5, lw=.6, color=GREY, shrinkA=0, shrinkB=0, zorder=z))
    def P(n): return xy[n]
    up, dn = bh/2, -bh/2
    # routed edges: (source, target) -> waypoints.  Upper channel: between a lane's rows 0 and 1; bottom row: row 2 of the C<0 lane.
    R = {}
    x4, y4 = P('thm:negC'); x9, y9 = P('thm:negCuniform'); x13, y13 = P('thm:miduniform'); x17, y17 = P('prop:Kcstar'); x18, y18 = P('prop:Kcfull')
    x23, y23 = P('thm:cover'); x20, y20 = P('thm:negCstripcusp'); x12, y12 = P('cor:cusps')
    yc = y4 + .5; R[('thm:negC', 'thm:miduniform')] = [(x4 + .3, y4 + up), (x4 + .3, yc), (x13 - .3, yc), (x13 - .3, y13 + up)]   # three separate levels
    yc1 = y4 + .6; R[('thm:miduniform', 'prop:Kcfull')] = [(x13 + .36, y13 + up), (x13 + .36, yc1), (x18 - .2, yc1), (x18 - .2, y18 + up)]
    yc2 = y4 + .73; R[('thm:miduniform', 'thm:cover')] = [(x13 + .2, y13 + up), (x13 + .2, yc2), (x23, yc2), (x23, y23 + up)]
    R[('thm:negCuniform', 'cor:cusps')] = [(x9 + bw/2, y9 + .25), (x12 - bw/2, y12 - .2)]
    for k, (n_, xs) in enumerate([('thm:negC', x4), ('thm:negCuniform', x9), ('thm:miduniform', x13), ('prop:Kcstar', x17)]):
        yy = y20 - .26 + .17*k; R[(n_, 'thm:negCstripcusp')] = [(xs + (.3 if k < 3 else -.25), y4 + dn), (xs + (.3 if k < 3 else -.25), yy), (x20 - bw/2, yy)]
    yl = y17 + dn - .2; R[('prop:Kcstar', 'thm:cover')] = [(x17 + .3, y17 + dn), (x17 + .3, yl), (x23 - .3, yl), (x23 - .3, y23 + dn)]
    (xa, ya), (xt, yt) = P('lem:corners'), P('thm:touch'); R[('lem:corners', 'thm:touch')] = [(xa + bw/2, ya), (xt - bw/2, yt)]   # the cell between them is empty
    R[('lem:Cfree', 'thm:cover')] = [(x23 + .1, y23 - lane_rs['thm:cover'] + up), (x23 + .1, y23 + dn)]
    # Theorem 7.4 (added 11 Dec 2026) is cited from the computer-assisted results of the first lane
    (x61, y61), (x62, y62), (x63, y63), (xN, yN) = P('thm:ranges'), P('thm:touch'), P('cor:onecurve'), P('thm:sharingnocoop')
    yA = y61 + dn - .1; R[('thm:ranges', 'thm:sharingnocoop')] = [(x61 + .3, y61 + dn), (x61 + .3, yA), (xN - .25, yA), (xN - .25, yN + up)]
    R[('cor:onecurve', 'thm:sharingnocoop')] = [(x63 + .25, y63 + dn), (x63 + .25, yN + .1), (xN - bw/2, yN + .1)]
    R[('thm:touch', 'thm:sharingnocoop')] = [(x62 + bw/2, y62 - .15), (xN - bw/2, yN - .15)]
    for a_, b_ in Ein:
        hop = (a_ == 'thm:negCuniform' and b_ in ('lem:cusps', 'cor:cusps')) or (a_, b_) == ('cor:onecurve', 'thm:sharingnocoop')   # these two cross the routed thm:negC -> thm:miduniform line
        if (a_, b_) in R: arrow(R[(a_, b_)], hop=hop); continue
        (x0, y0), (x1, y1) = P(a_), P(b_)
        if abs(x1 - x0) < 1e-9:   # same column; enter left of the marks under the upper box
            xo = x0 - .3 if (y1 > y0 and badges[b_]) else x0
            arrow([(xo, y0 + (up if y1 > y0 else dn)), (xo, y1 + (dn if y1 > y0 else up))], hop=hop)
        else:
            assert abs(x1 - x0) < DX + 1e-9, (a_, b_)   # only neighbouring columns are joined directly
            dy = .2*np.sign(y1 - y0); arrow([(x0 + bw/2, y0 + dy), (x1 - bw/2, y1 - dy)])
    for n, (x, y) in xy.items():
        box(n, x, y)
        bb = badges[n]
        for k, f in enumerate(bb): a.plot([x + .12*(k - (len(bb) - 1)/2)], [y - bh/2 - .1], FOUND[f][0], ms=2.9, mfc=INK, mec=INK, zorder=5, clip_on=False)
    a.legend(handles=[Patch(fc=HAND, ec=INK, lw=.7, label='proof by hand'), Patch(fc=SMALLC, ec=INK, lw=.7, label='small interval certificate'),
                        Patch(fc=COMPC, ec=INK, lw=.7, label='computer-assisted\n(interval arithmetic)'), Patch(fc='w', ec=INK, lw=.7, ls=(0, (3, 1.5)), label='part not checked by the author'),
                        Line2D([], [], color=GREY, lw=.7, marker='>', ms=3, label='$A\\to B$: proof of $B$ cites $A$'),
                        Line2D([], [], ls='', marker='s', ms=3, mfc=INK, mec=INK, label='mark under a box: its proof cites\nthe result with that mark'), Patch(fc='none', ec='none', label='$\\dagger$ lighter check (see caption)')],
               loc='center', ncol=2, bbox_to_anchor=(5.05, -(bands[-1][1] + bands[-1][2]/2)), bbox_transform=a.transData, frameon=False, fontsize=7, handlelength=1.5, columnspacing=1.0, labelspacing=.35)
    F.save(fig, 'depgraph.pdf'); return info

# ---------------------------------------------------------------- not for the paper: cover art and an animation
def fig_art():
    """2400 x 2400 px escape-time render of the worked example at eps = 1e-6 (data: delay_art.npz, 401 x 401 starts), with the
    eps = 0 boundary and a few orbits.  Colour = log(sqrt(eps) T_eps).  The boundary is a smooth curve, not a fractal."""
    d = np.load(os.path.join(DER, 'delay_art.npz')); v = d['v']; Z = d['eps_1e-06']; info = {}
    # two colour scales: above the boundary log10(sqrt(eps) T) (warm); below it log10(kappa* - sqrt(eps) T + 0.05) (cool), so the
    # approach to kappa* below the boundary is visible instead of one flat colour.  Values at the clip limits are noted in the README.
    below = Z > KAP/2; La = np.log10(np.clip(Z, 10**-.5, None)); Zt = float(Z[below].max()); info['largest sqrt(eps) T below'] = round(Zt, 3)
    Lb = np.log10(Zt - np.minimum(Z, Zt) + .05)   # monotone in Z (|kappa* - Z| was not: 41% of starts have Z > kappa*, which drew a false ridge)
    info['log10 range above / below'] = ((round(float(La[~below].min()), 3), round(float(La[~below].max()), 3)), (round(float(Lb[below].min()), 3), round(float(Lb[below].max()), 3)))
    ca = LinearSegmentedColormap.from_list('warm', ['#3b1f5c', '#8c2f5a', '#e0703a', '#f6c66b', '#fff3d6'])
    cb_ = LinearSegmentedColormap.from_list('cool', ['#0b2a4a', '#1d5c8c', '#2c7fb8', '#7fc4de', '#e6f4f8'])
    ls = mpl.colors.LightSource(azdeg=315, altdeg=35)
    ra = ls.shade(La, cmap=ca, vert_exag=6, blend_mode='soft', vmin=-.5, vmax=1.75); LbM = float(np.log10(Zt - KAP/2 + .05)); rb = ls.shade(-Lb, cmap=cb_, vert_exag=6, blend_mode='soft', vmin=-.2, vmax=.85)
    rgb = np.where(below[..., None], rb, ra)
    fig = plt.figure(figsize=(8, 8), dpi=300); a = fig.add_axes([0, 0, 1, 1]); a.axis('off')
    a.imshow(rgb, origin='lower', extent=[v[0], v[-1], v[0], v[-1]], interpolation='bicubic')
    sig, Cs = F.touch_values(); M0 = Model('power', .25, .5, 1., .35, C=Cs); X, Y = F.curve(M0, sig, off=1e-3); a.plot(X, Y, color='w', lw=2.6, alpha=.6); a.plot(X, Y, color='#1a0b2e', lw=1.0)
    from scipy.integrate import solve_ivp
    M1 = Model('power', .25, .5, 1., .35, C=Cs + 1e-6)
    for p in [(.05, .9), (.9, .05), (.1, .6), (.6, .1), (.25, .3), (.3, .25), (.7, .75), (.75, .7), (.2, .2), (.45, .62), (.62, .45)]:
        sol = solve_ivp(lambda t, q: M1.F(q), (0, 4e5), [F.lg(p[0]), F.lg(p[1])], method='LSODA', rtol=1e-9, atol=1e-11, dense_output=True)
        t = np.r_[0, np.logspace(-1, np.log10(sol.t[-1]), 3000)]; P = F.ex(sol.sol(t)); k = (P > .02).all(0) & (P < .98).all(0)
        a.plot(P[0][k], P[1][k], color='w', lw=.5, alpha=.55)
    a.set_xlim(v[0], v[-1]); a.set_ylim(v[0], v[-1])
    fig.savefig(os.path.join(EXTRA, 'art.png'), dpi=300, metadata={'Software': None}); plt.close(fig)
    # a key for the two colour scales (without the hill shading)
    k = plt.figure(figsize=(4.6, 1.6)); k.text(.5, .98, 'key without the hill shading of art.png', fontsize=7, ha='center', va='top', color='#555555'); k1 = k.add_axes([.06, .62, .88, .12]); k2 = k.add_axes([.06, .2, .88, .12])
    c1 = k.colorbar(mpl.cm.ScalarMappable(mpl.colors.Normalize(-.5, 1.75), ca), cax=k1, orientation='horizontal'); c1.set_ticks([-.5, 0, .5, 1, 1.5])
    c1.set_ticklabels(['$\\leq0.32$', '$1$', '$3.2$', '$10$', '$32$']); k1.set_title('above the boundary (warm): $\\sqrt{\\varepsilon}\\,T_\\varepsilon$', fontsize=8, pad=3)
    c2 = k.colorbar(mpl.cm.ScalarMappable(mpl.colors.Normalize(-.2, .85), cb_), cax=k2, orientation='horizontal', extend='both')   # same norm as the shading, on -Lb
    lo, top = Zt + .05 - 10**.2, Zt + .05 - 10**-.85; tv = [lo, 115, 115.5, top]; c2.set_ticks([-np.log10(Zt - v + .05) for v in tv]); c2.set_ticklabels(['$\\leq%.1f$' % lo, '$115$', '$115.5$', '$\\geq%.2f$' % top])
    k2.set_title('below the boundary (cool): $\\sqrt{\\varepsilon}\\,T_\\varepsilon$ (log scale in distance to its largest value)', fontsize=8, pad=3)
    for q in (k1, k2): q.tick_params(labelsize=7, length=2)
    k.savefig(os.path.join(EXTRA, 'art_key.png'), dpi=200, metadata={'Software': None}); plt.close(k); return info

def fig_gif():
    """Animated GIF: 1681 starts on a 41 x 41 grid, eps = 1e-4, moving through the ghost; inset: close-up of the ghost; right: share of
    starts with min p >= 0.95 against sqrt(eps) t.  Data: delay_movie.npz."""
    from matplotlib.animation import FuncAnimation, PillowWriter
    d = np.load(os.path.join(DER, 'delay_movie.npz')); P, ts = d['P'], d['ts']; info = {}
    sig, Cs = F.touch_values(); M0 = Model('power', .25, .5, 1., .35, C=Cs); X, Y = F.curve(M0, sig, off=1e-3)
    p0 = P[:, :, 0]; below = p0[:, 1] < np.interp(p0[:, 0], X[::-1] if X[0] > X[-1] else X, Y[::-1] if X[0] > X[-1] else Y)
    out = (P.min(1) >= .95); first = np.where(out.any(1), out.argmax(1), len(ts)); frac = np.array([(first <= k).mean() for k in range(len(ts))])
    info['share out at the end, below / above the boundary'] = (round(float(out[below, -1].mean()), 3), round(float(out[~below, -1].mean()), 3))
    R0 = .02; near = (np.abs(P - ZB).max(1) < R0).sum(0); info['max number within 0.02 of the ghost'] = int(near.max())
    old = {k: plt.rcParams[k] for k in ('text.usetex', 'mathtext.fontset', 'font.family', 'font.serif', 'axes.formatter.use_mathtext')}
    plt.rcParams.update({'text.usetex': False, 'mathtext.fontset': 'cm', 'font.family': 'serif', 'font.serif': ['cmr10'], 'axes.formatter.use_mathtext': True})
    fig = plt.figure(figsize=(11.2, 5.0), dpi=130); a = fig.add_axes([.05, .17, .34, .68]); b = fig.add_axes([.665, .17, .32, .62])
    fig.suptitle('Ghost of a vanished trap: $\\gamma=1/4$, $\\rho=1/2$, $\\eta=1$, $\\tau=0.35$, $C=C^*+\\varepsilon$, $\\varepsilon=10^{-4}$ (numerical)', fontsize=13, y=.985)
    col = np.where(below, BLUE, AMBER)
    a.plot(X, Y, color=RED, lw=1.4); a.plot([0, 1], [0, 1], color='#999999', lw=.7, ls='--')
    a.set_xlim(0, 1); a.set_ylim(0, 1); a.set_aspect('equal'); a.set_xlabel('$p_1$', fontsize=13); a.set_ylabel('$p_2$', fontsize=13); a.tick_params(labelsize=11)
    sc = a.scatter(P[:, 0, 0], P[:, 1, 0], s=5, c=col, lw=0, zorder=5)
    a.legend(handles=[Line2D([], [], ls='', marker='o', mfc=BLUE, mec='none', ms=6, label='start below the boundary'), Line2D([], [], ls='', marker='o', mfc=AMBER, mec='none', ms=6, label='start above it'),
                      Line2D([], [], color=RED, lw=1.4, label='boundary at $\\varepsilon=0$')], loc='upper left', bbox_to_anchor=(-.05, -.115), ncol=3, fontsize=10, frameon=False, handletextpad=.3, columnspacing=.8)
    q = fig.add_axes([.43, .38, .19, .19*11.2/5.0*.0 + .4]); q.set_aspect('equal'); q.set_title('close-up of the small square', fontsize=10); q.set_xlim(ZB - R0, ZB + R0); q.set_ylim(ZB - R0, ZB + R0); q.set_xticks([ZB - R0, ZB + R0]); q.set_xticklabels(['$\\bar z-0.02$', '$\\bar z+0.02$'], fontsize=8); [t_.set_ha(h_) for t_, h_ in zip(q.get_xticklabels(), ('left', 'right'))]; q.set_yticks([]); q.set_facecolor('w')
    for sp in q.spines.values(): sp.set_visible(True); sp.set_linewidth(.8)
    q.plot(X, Y, color=RED, lw=1.2); q.plot([0, 1], [0, 1], color='#999999', lw=.7, ls='--'); sq = q.scatter(P[:, 0, 0], P[:, 1, 0], s=9, c=col, lw=0, zorder=5)
    a.add_patch(Rectangle((ZB - R0, ZB - R0), 2*R0, 2*R0, fc='none', ec=INK, lw=.8, zorder=6)); fig.add_artist(mpl.patches.ConnectionPatch((ZB + R0, ZB), (0, .5), coordsA=a.transData, coordsB=q.transAxes, lw=.6, color=INK))
    tt = a.set_title('', fontsize=12)
    fb = np.array([(first[below] <= k).mean() for k in range(len(ts))]); fa = np.array([(first[~below] <= k).mean() for k in range(len(ts))])
    for f_, c_ in ((fb, BLUE), (fa, AMBER), (frac, INK)): b.plot(ts, f_, color=c_, lw=1.0, alpha=.25)
    lb, = b.plot([], [], color=BLUE, lw=2); la, = b.plot([], [], color=AMBER, lw=2); ln, = b.plot([], [], color=INK, lw=1.4, ls='--')
    b.legend(handles=[Line2D([], [], color=AMBER, lw=2, label='starts above the boundary'), Line2D([], [], color=BLUE, lw=2, label='starts below it'),
                      Line2D([], [], color=INK, lw=1.4, ls='--', label='all starts'), Line2D([], [], color='#BBBBBB', lw=1, label='faint: the whole run')], loc='center', bbox_to_anchor=(.6, .76), fontsize=9.5, frameon=False)
    for xv in (KAP/2, KAP): b.axvline(xv, color='#BBBBBB', lw=.7)
    b.set_xticks([0, KAP/2, KAP]); b.set_xticklabels(['$0$', '$\\kappa^*/2$', '$\\kappa^*$']); b.set_ylim(0, 1.02); b.set_xlim(0, ts[-1]); b.tick_params(labelsize=11)
    b.set_xlabel('$\\sqrt{\\varepsilon}\\,t$', fontsize=13); b.set_ylabel('share with $\\min\\,p\\geq 0.95$', fontsize=12)
    b.set_title('share of starts that have left', fontsize=13)
    def upd(k):
        sc.set_offsets(P[:, :, k]); sq.set_offsets(P[:, :, k]); ln.set_data(ts[:k+1], frac[:k+1]); lb.set_data(ts[:k+1], fb[:k+1]); la.set_data(ts[:k+1], fa[:k+1]); tt.set_text('$\\sqrt{\\varepsilon}\\,t = %.1f$;  starts in the small square: %d' % (ts[k], near[k])); return sc, sq, ln, tt
    an = FuncAnimation(fig, upd, frames=[0]*30 + list(range(len(ts))) + [len(ts) - 1]*30, blit=False)   # hold 1.5 s at both ends
    an.save(os.path.join(EXTRA, 'ghost.gif'), writer=PillowWriter(fps=20)); plt.close(fig)
    plt.rcParams.update(old)
    return info

if __name__ == '__main__':
    import scipy, mpmath, matplotlib
    print('python %s, numpy %s, scipy %s, matplotlib %s, mpmath %s' % (sys.version.split()[0], np.__version__, scipy.__version__, matplotlib.__version__, mpmath.__version__))
    for n in (sys.argv[1:] or ['fig_uncert', 'fig_delaymap', 'fig_voxels', 'fig_regimes', 'fig_depgraph']):
        print(n)
        for k, v in globals()[n]().items(): print('   %s: %s' % (k, v))
