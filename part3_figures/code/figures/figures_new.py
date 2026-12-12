"""New figures for the Nonlinearity version (6 December 2026).  Same style and helpers as figures_basins.py.

  negC.pdf          main paper, Section 9: the two negative-C geometries, on the two examples whose assumptions are verified
                    (Corollary cor:negCexample for C < -tau, Corollary cor:cusps for -tau < C < 0).  Boundaries traced numerically.
  delay.pdf         main paper, Section 10: the three delay classes in the worked example (gamma = 1/4, rho = 1/2, eta = 1, tau = 0.35).
                    (a), (b) at eps = 0, (c) at eps = 1e-6.  Numerical; the cone opening theta_0 in (b) is illustrative.
  cover.pdf         supplement: certified share of the admissible volume after each pass (values from logs/cover_volume_r5.log).
  delay_conv.pdf    supplement: |sqrt(eps) T_eps - limit| and the gap of the near-curve start (values from logs/half_delay_ext.log, made by code/half_delay_ext.py).

Numerical methods are those of figures_basins.py (boundary curves: backward LSODA from the saddle or touch point; every shaded basin
is tested by check_boundary and by following the seeds of the drawn trajectories).  Extra here:
  delay (c): LSODA in logits, rtol 1e-11, atol 1e-13, at C = C* + 1e-6, until min p >= 0.95.
  negC (d): X and g evaluated on a 400 x 400 log-spaced grid of (u, x) = (1 - y, x), u in [1e-4, 0.3], x in [1e-10, 1].
None of this is an interval proof.   Run (from this folder): python -I -B figures_new.py"""
import os, sys, math, re, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import figures_basins as F
from figures_basins import plt, Rectangle, Patch, Line2D, solve_ivp, brentq, Model
from figures_basins import W, RED, BLUE, FLOW, AMBER, INK, LOW, UP, lg, ex
OUT = os.path.join(HERE, '..', '..', 'manuscript', 'figs'); F.OUT = OUT
LOGS = os.path.join(HERE, '..', '..', 'logs')
DRAIN = dict(fc='none', ec='#555555', hatch='.....', lw=.6)
def frame(q):
    for sp in q.spines.values(): sp.set_visible(True); sp.set_linewidth(.6)
    q.tick_params(labelsize=7.5, length=2, pad=1.5)

# ---------------------------------------------------------------- Figure: negative C (Section 9)
def fig_negC():
    info = {}
    fig = plt.figure(figsize=(W, 5.25))
    a = fig.add_axes([.085, .555, .40, .385]); b = fig.add_axes([.585, .555, .40, .385]); c = fig.add_axes([.085, .19, .385, .235]); d = fig.add_axes([.625, .19, .35, .235])
    # (a) Corollary cor:negCexample: w = q^(1/2), rho = 3/5, eta = 3/10, tau = 1/10, C = -1/5.  q* = 2/79.
    MA = Model('power', .5, .6, .3, .1, C=-.2); z = F.zeros(MA); assert len(z) == 1; s = z[0]; q = 2/79
    X, Y = F.curve(MA, s, stop=14.); assert abs(X[0] - q) < 1e-4, X[0]
    info['(a) saddle, traced end, q*'] = (round(s, 4), float(X[0]), q)
    xx = np.r_[0, q, X, 1, 1]; yy = np.r_[1, 1, Y, q, 0]
    a.fill_between(xx, 0, yy, color=LOW, lw=0, zorder=0); a.fill_between(xx, yy, 1, color=UP, lw=0, zorder=0)
    info['(a) starts tested beside the boundary'] = F.check_boundary(MA, s, xx, yy); info['(a) trajectories'] = F.flow(a, MA, s, xx, yy)
    for r in (Rectangle((0, 0), .02, 1), Rectangle((0, 0), 1, .02), Rectangle((0, 0), .35, .35)): r.set(**DRAIN, zorder=3); a.add_patch(r)
    F.boundary(a, X, Y, s, at=(.6,)); F.diagonal(a, [0, s, 1], [-1, 1]); F.sink(a, 0.); F.sink(a, 1.); F.saddle(a, s); F.edgept(a, q, 1); F.edgept(a, 1, q)
    F.square(a, '(a) $C<-\\tau$: edge endpoint')
    F.label(a, .08, .27, '$\\Omega_-$', bg=LOW); F.label(a, .55, .30, 'to $(0,0)$', bg=LOW); F.label(a, .80, .955, 'to $(1,1)$', bg=UP, fontsize=8)
    F.label(a, .14, .93, '$(q^*,1)$', bg=LOW); F.label(a, .90, .10, '$(1,q^*)$', bg=LOW)
    # (b) Corollary cor:cusps: w = q^(1/2), rho = 3/5, eta = 3/10, tau = 3/10, C = -1/10.  phi(u) = min(u^2/2, 1/20).
    MB = Model('power', .5, .6, .3, .3, C=-.1); z = F.zeros(MB); assert len(z) == 1; sB = z[0]
    XB, YB = F.curve(MB, sB, stop=14.); info['(b) saddle, traced ends'] = (round(sB, 5), (float(XB[0]), float(1-YB[0])))
    xb = np.r_[0, XB, 1]; yb = np.r_[1, YB, 0]
    b.fill_between(xb, 0, yb, color=LOW, lw=0, zorder=0); b.fill_between(xb, yb, 1, color=UP, lw=0, zorder=0)
    info['(b) starts tested beside the boundary'] = F.check_boundary(MB, sB, xb, yb); info['(b) trajectories'] = F.flow(b, MB, sB, xb, yb)
    phi = lambda u: np.minimum(u**2/2, 1/20); yv = np.linspace(0, 1, 801); xv = phi(1 - yv)
    for P in (np.c_[np.r_[0, xv, 0], np.r_[0, yv, 1]], np.c_[np.r_[0, yv, 1], np.r_[0, xv, 0]]): b.add_patch(plt.Polygon(P, closed=True, **DRAIN, zorder=3))
    b.add_patch(Rectangle((0, 0), .2, .2, **DRAIN, zorder=3))
    F.boundary(b, XB, YB, sB, at=(.55,)); F.diagonal(b, [0, sB, 1], [-1, 1]); F.sink(b, 0.); F.sink(b, 1.); F.saddle(b, sB)
    F.square(b, '(b) $-\\tau<C<0$: corner endpoint')
    b.annotate('$\\mathcal S$', (.025, .40), (.15, .43), fontsize=8.5, ha='center', va='center', zorder=11, bbox=dict(boxstyle='square,pad=.12', fc=LOW, ec='none', alpha=.88), arrowprops=dict(arrowstyle='-', lw=.6))
    b.annotate('$\\iota\\mathcal S$', (.40, .025), (.43, .14), fontsize=8.5, ha='center', va='center', zorder=11, bbox=dict(boxstyle='square,pad=.12', fc=LOW, ec='none', alpha=.88), arrowprops=dict(arrowstyle='-', lw=.6)); F.label(b, .55, .30, 'to $(0,0)$', bg=LOW); F.label(b, .80, .955, 'to $(1,1)$', bg=UP, fontsize=8)
    # (c) the top-left corner of (a): u = 1 - p2 on a log scale, p1 linear
    u = np.logspace(-6, -1, 400)
    def side(X_, Y_):
        m = (1 - Y_ > 0) & (X_ < .5); return 1 - Y_[m], X_[m]
    uA, xA = side(X, Y); o = np.argsort(uA); uA, xA = uA[o], xA[o]
    c.fill_between(uA, 0, xA, color=LOW, lw=0); c.fill_between(uA, xA, .2, color=UP, lw=0)
    c.fill_between([1e-6, 1e-1], 0, .02, **DRAIN); c.plot(uA, xA, color=RED, lw=1.6); c.axhline(q, color=INK, lw=.6, ls=(0, (4, 2)))
    c.set_xscale('log'); c.set_xlim(1e-6, 4e-2); c.set_ylim(0, .2); c.minorticks_off()
    c.set_xticks([1e-6, 1e-4, 1e-2]); c.set_xticklabels(['$10^{-6}$', '$10^{-4}$', '$10^{-2}$']); c.set_yticks([q, .1, .2]); c.set_yticklabels(['$q^*$', '$0.1$', '$0.2$'])
    c.set_xlabel('distance to the top edge, $1-p_2$', labelpad=1); c.set_ylabel('$p_1$', labelpad=1); c.set_title('(c) the top-left corner of (a)', pad=5)
    F.label(c, 3e-3, .165, 'to $(1,1)$', bg=UP, fontsize=8); F.label(c, 7e-3, .037, 'to $(0,0)$', bg=LOW, fontsize=8); F.label(c, 1e-5, .01, '$\\Omega_-$', fontsize=8)
    info['(c) p1 on the curve at 1-p2 = 1e-2, 1e-4, 1e-6'] = [float(np.interp(v, uA, xA)) for v in (1e-2, 1e-4, 1e-6)]
    # (d) the top-left corner of (b) on log scales
    U, Xg = np.meshgrid(np.logspace(-4, math.log10(.3), 400), np.logspace(-10, 0, 400)); uu = U[0]; xg = Xg[:, 0]
    Xv = np.vectorize(lambda p, w: MB.X(p, 1 - w))(Xg, U); neg = (Xv < 0).astype(float); Gv = np.vectorize(lambda p, w: MB.g(p, 1 - w))(Xg, U)
    info['(d) grid points with X<0 outside the drained cusp'] = int(((Xv < 0) & (Xg > phi(U))).sum())
    uB, xB = side(XB, YB); o = np.argsort(uB); uB, xB = uB[o], xB[o]
    d.fill_between(uB, 1e-10, xB, color=LOW, lw=0); d.fill_between(uB, xB, 1, color=UP, lw=0)
    d.contourf(uu, xg, neg, levels=[.5, 1.5], colors=[F.NEGF], alpha=.85); h = d.contourf(uu, xg, neg, levels=[.5, 1.5], colors='none', hatches=['/////']); h.set_edgecolor(F.NEGH); h.set_linewidth(0)
    d.contour(uu, xg, neg, levels=[.5], colors=[F.NEGH], linewidths=.8)
    d.fill_between(uu, 1e-10, phi(uu), **DRAIN); d.plot(uu, phi(uu), color='#555555', lw=.7); d.plot(uB, xB, color=RED, lw=1.6); d.contour(uu, xg, Gv, levels=[0], colors=[INK], linewidths=.9, linestyles=[(0, (4, 2))])
    d.set_xscale('log'); d.set_yscale('log'); d.set_xlim(1e-4, .1); d.set_ylim(1e-10, 1); d.minorticks_off()
    d.set_xticks([1e-4, 1e-3, 1e-2, 1e-1]); d.set_xticklabels(['$10^{-4}$', '$10^{-3}$', '$10^{-2}$', '$10^{-1}$']); d.set_yticks([1e-10, 1e-5, 1]); d.set_yticklabels(['$10^{-10}$', '$10^{-5}$', '$10^0$'])
    d.set_xlabel('distance to the top edge, $1-p_2$', labelpad=1); d.set_ylabel('$p_1$', labelpad=1); d.set_title('(d) the top-left corner of (b)', pad=5)
    F.label(d, 2.5e-3, 3e-1, 'to $(1,1)$', bg=UP, fontsize=8); F.label(d, 1.2e-3, 2e-5, 'to $(0,0)$', bg=LOW, fontsize=8)
    F.label(d, 4e-4, 3e-9, '$\\mathcal S$', fontsize=8); pass
    sc = lambda j: xg[int(np.argmax(Gv[:, j] > 0))] / uu[j]
    info['(d) first grid x with g > 0, as a multiple of 1-p2, at 1-p2 = %.1e, %.1e, %.1e' % (uu[0], uu[200], uu[300])] = [round(float(sc(j)), 3) for j in (0, 200, 300)]
    gz = lambda u: brentq(lambda x: MB.g(x, 1 - u), 1e-3*u, .9*u)/u      # exact root of g(., 1-u) below the curve (g < 0 at 1e-3 u, > 0 at 0.9 u)
    info['(d) exact root of g = 0, as a multiple of 1-p2, at 1-p2 = 1e-4, 1e-3, 1e-2, 0.1'] = [round(gz(u), 3) for u in (1e-4, 1e-3, 1e-2, .1)]
    ug = 1.5e-2; F.label(d, ug, gz(ug)*ug*6, '$g=0$', fontsize=8, bg=LOW)           # inline label on the dashed line
    info['(d) min/max of that ratio over 1-p2 in [1e-4, 0.1] (200 points)'] = (lambda r: (round(min(r), 3), round(max(r), 3)))([gz(u) for u in np.logspace(-4, -1, 200)])
    F.label(d, 3e-2, 1e-8, '$X<0$', fontsize=8, bg='w')
    info['(d) p1/(1-p2) on the curve at 1-p2 = 1e-3, 1e-4'] = [float(np.interp(v, uB, xB))/v for v in (1e-3, 1e-4)]
    hs = F.handles('attr', 'usaddle', 'edge', 'nbnd', 'flow', 'neg', 'diag'); hs[6].set_label('diagonal'); hs[2].set_label('edge point $(q^*,1)$, $(1,q^*)$')
    fig.legend(handles=hs + [Patch(**DRAIN, label='drained (computer-assisted)')],
               loc='lower center', ncol=3, columnspacing=.8, handlelength=1.3, fontsize=7.4, bbox_to_anchor=(.5, -.003))
    F.save(fig, 'negC.pdf'); return info

def bkap():
    """zbar, b = -R_tau''(zbar)/2 and kappa* in mpmath (40 digits), for the worked example of Section 10 (S = 1)."""
    import mpmath as mp
    with mp.workdps(40):
        M = Model('power', mp.mpf(1)/4, mp.mpf(1)/2, mp.mpf(1), mp.mpf(35)/100, C=mp.mpf(0), m=mp); k = mp.mpf(1)/4*(mp.mpf(1)/2)**(mp.mpf(1)/4)
        R = lambda z: -M.D(z)/(k*mp.sqrt(z)); zb = mp.findroot(lambda z: mp.diff(R, z), mp.mpf('0.4797593')); b = -mp.diff(R, zb, 2)/2
        return float(zb), float(b), float(mp.pi/(zb*(1-zb)**2*k*mp.sqrt(zb)*mp.sqrt(b)))

# ---------------------------------------------------------------- Figure: the three delay classes (Section 10)
def fig_delay():
    info = {}; sig, Cs = F.touch_values(); M0 = Model('power', .25, .5, 1., .35, C=Cs); info['zbar, C*'] = (sig, Cs)
    Rt = lambda z: Cs - M0.D(z)/(.25*.5**.25*z**.5)            # R_tau(z), since D = Gamma (C - R_tau) with Gamma = gamma rho^gamma z^(2 gamma)
    zb_, b2, kap = bkap(); assert abs(zb_ - sig) < 1e-14; info['b, kappa* (mpmath)'] = (b2, kap)
    assert abs(kap - 115.38) < .01
    T1, TN, TE = (.30, .36), (.4102285, .55), (.45, .62)
    X, Y = F.curve(M0, sig, off=1e-3); info['curve height at p1 = 0.4102285, from the trace (started 1e-3 off the touch point in logits)'] = float(np.interp(TN[0], X, Y)); assert abs(np.interp(TN[0], X, Y) - TN[1]) < 1e-5
    def endpoint(p, T=2000):                                       # where the eps = 0 orbit ends up: (zbar - m, s) at time T
        sol = solve_ivp(lambda t, q: M0.F(q), (0, T), [lg(p[0]), lg(p[1])], method='LSODA', rtol=1e-12, atol=1e-14); P = ex(sol.y[:, -1:]); return float(sig - P.min()), float(.5*math.log(P.max()/P.min()))
    nu, sN = endpoint(TN); dU, _ = endpoint((TN[0], TN[1] + 1e-7)); info['(a) eps=0 end of (0.4102285,0.55): zbar - m, s'] = (nu, sN); info['(a) eps=0 end of (0.4102285,0.5500001): zbar - m'] = dU
    assert 0 < nu < 1e-7 and sN < 1e-9 and dU < 0                   # the first ends on the diagonal just below zbar (tangential side); the second passes above
    lo_, hi_ = TN[1], TN[1] + 1e-7                                  # bisection on the sign of zbar - m at the end: a sharper curve height than the trace
    for _ in range(14):
        mid = .5*(lo_ + hi_); lo_, hi_ = (mid, hi_) if endpoint((TN[0], mid))[0] > 0 else (lo_, mid)
    info['curve height at p1 = 0.4102285 by bisection (bracket)'] = (lo_, hi_)
    info['(a) predicted gap to the centre, (kappa*/pi) nu sqrt(b/eps), eps = 1e-6, 1e-7, 1e-8'] = [round(kap/math.pi*nu*math.sqrt(b2/e), 6) for e in (1e-6, 1e-7, 1e-8)]
    H = 3.9; fig = plt.figure(figsize=(W, H)); a = fig.add_axes([.09, .91 - .43*W/H, .43, .43*W/H]); b = fig.add_axes([.635, .655, .335, .255]); c = fig.add_axes([.635, .265, .335, .255])
    # (a) the plane near the ghost, eps = 0
    xx = np.r_[0, X, 1]; yy = np.r_[1, Y, 0]
    a.fill_between(xx, 0, yy, color=LOW, lw=0, zorder=0); a.fill_between(xx, yy, 1, color=UP, lw=0, zorder=0)
    info['(a) starts tested beside the curve'] = F.check_boundary(M0, sig, xx, yy)
    a.plot([0, 1], [0, 1], color=BLUE, lw=.8, zorder=3); a.plot(X, Y, color=RED, lw=1.5, solid_capstyle='butt', zorder=4)
    def orbit(p, T=4000, n=4000):
        sol = solve_ivp(lambda t, q: M0.F(q), (0, T), [lg(p[0]), lg(p[1])], method='LSODA', rtol=1e-11, atol=1e-13, t_eval=np.linspace(0, T, n)); return ex(sol.y)
    sty = {T1: ('-', BLUE), TN: ((0, (4, 2)), RED), TE: ((0, (1, 1.2)), AMBER)}
    for p in (T1, TN, TE):
        P = orbit(p)
        for k in ((0, 1), (1, 0)):
            a.plot(P[k[0]], P[k[1]], ls=sty[p][0], color=INK, lw=1.1, zorder=5); a.plot([p[k[0]]], [p[k[1]]], 'o', ms=3, color=INK, zorder=6)
    F.touch(a, sig, ms=6)
    a.set_xlim(.28, .68); a.set_ylim(.28, .68); a.set_aspect('equal'); a.set_xticks([.3, sig, .6]); a.set_yticks([.3, sig, .6])
    a.set_xticklabels(['$0.3$', '$\\bar z$', '$0.6$']); a.set_yticklabels(['$0.3$', '$\\bar z$', '$0.6$']); a.set_xlabel('$p_1$', labelpad=1); a.set_ylabel('$p_2$', labelpad=1)
    a.set_title('(a) starts at $\\varepsilon=0$', pad=7)
    F.label(a, .53, .325, '$\\sqrt\\varepsilon\\,T_\\varepsilon\\to\\kappa^*$', bg=LOW, fontsize=8); F.label(a, .565, .665, '$\\sqrt\\varepsilon\\,T_\\varepsilon\\to0$', bg=UP, fontsize=8)
    # (b) the same three orbits in (delta, s)
    th0 = .8                                                       # illustrative cone opening; theta_0 = k/(4 K_1) is not computed
    dv = np.linspace(0, .2, 50); b.fill_between(dv, 0, th0*dv, color='#E4E4E4', lw=0, zorder=0); b.plot(dv, th0*dv, color='#555555', lw=.7, ls=(0, (4, 2)), zorder=1)
    for p in (T1, TN, TE):
        P = orbit(p, T=3000, n=20000); m, Mx = P.min(0), P.max(0); d, s = sig - m, .5*np.log(Mx/m); k = d > -.06
        b.plot(d[k], s[k], ls=sty[p][0], color=INK, lw=1.0, zorder=3); b.plot([d[0]], [s[0]], 'o', ms=3, color=INK, zorder=4)
        if p == TN: info['(b) s/delta at delta = 1e-3, orbit of (0.4102285,0.55)'] = float(s[np.searchsorted(-d, -1e-3)]/d[np.searchsorted(-d, -1e-3)])
    F.touch(b, 0, 0, ms=5); b.axvline(0, color='#888888', lw=.5, zorder=0)
    b.set_xlim(-.06, .2); b.set_ylim(0, .17); b.set_xticks([0, .1, .2]); b.set_yticks([0, .05, .1, .15]); b.set_yticklabels(['$0$', '$0.05$', '$0.1$', '$0.15$']); b.tick_params(axis='y', labelsize=7.5); b.set_xlabel('$\\delta=\\bar z-m$', labelpad=0); b.set_ylabel('$s$', labelpad=1)
    b.text(.12, .118, '$s=\\theta_0\\delta$', fontsize=8, ha='center', va='bottom', bbox=dict(boxstyle='square,pad=.08', fc='w', ec='none', alpha=.9)); b.set_title('(b) the cone at $(\\bar z,\\bar z)$', pad=4)
    # (c) m(t) at eps = 1e-6, time scaled by sqrt(eps)
    eps = 1e-6; M1 = Model('power', .25, .5, 1., .35, C=Cs+eps); lo = lg(.95)
    ev = lambda t, q: min(q) - lo; ev.terminal = True
    ZC = (sig, sig)
    for p in (ZC, T1, TN, TE):
        sol = solve_ivp(lambda t, q: M1.F(q), (0, 300/math.sqrt(eps)), [lg(p[0]), lg(p[1])], method='LSODA', rtol=1e-11, atol=1e-13, events=ev, dense_output=True)
        assert sol.status == 1; t = np.linspace(0, sol.t[-1], 4000); P = ex(sol.sol(t))
        if p == ZC: c.plot(math.sqrt(eps)*t, P.min(0), color='#BBBBBB', lw=3.0, zorder=1, solid_capstyle='butt')
        else: c.plot(math.sqrt(eps)*t, P.min(0), ls=sty[p][0], color=INK, lw=1.0, zorder=3)
        info['(c) sqrt(eps) T at eps=1e-6, start %s' % (p,)] = round(math.sqrt(eps)*sol.t[-1], 2)
    c.axhline(sig, color='#888888', lw=.5, ls=(0, (1, 1.5))); c.axhline(.95, color='#888888', lw=.5, ls=(0, (1, 1.5)))
    for v in (kap/2, kap): c.axvline(v, color='#BBBBBB', lw=.6, zorder=0)
    c.set_xlim(-6, 130); c.set_ylim(.25, 1); c.set_xticks([0, kap/2, kap]); c.set_xticklabels(['$0$', '$\\kappa^*/2$', '$\\kappa^*$']); c.set_yticks([.3, sig, .95]); c.set_yticklabels(['$0.3$', '$\\bar z$', '$m_1$'])
    c.set_xlabel('$\\sqrt\\varepsilon\\,t$\\quad($\\varepsilon=10^{-6}$)', labelpad=0); c.set_ylabel('$m=\\min p$', labelpad=1); c.set_title('(c) time spent at the ghost', pad=4)
    c.annotate('dashed and grey\nleave together', xy=(kap/2 + 1, .72), xytext=(8, .8), fontsize=7, ha='left', va='center', arrowprops=dict(arrowstyle='-', lw=.5, color='#555555'), bbox=dict(boxstyle='square,pad=.1', fc='w', ec='none', alpha=.9))
    fig.legend(handles=[Line2D([], [], color=INK, lw=1, ls='-', label='start $(0.30,0.36)$, below the boundary'), Line2D([], [], color=INK, lw=1, ls=(0, (4, 2)), label='start $(0.4102285,0.55)$, $3.5{\\times}10^{-8}$ below it'),
                        Line2D([], [], color=INK, lw=1, ls=(0, (1, 1.2)), label='start $(0.45,0.62)$, above it'), Line2D([], [], color='#BBBBBB', lw=3.0, label='start $(\\bar z,\\bar z)$, in (c) only'),
                        Line2D([], [], color=RED, lw=1.5, label='boundary at $\\varepsilon=0$ (numerical); on it,\nnon-tangential starts: $\\sqrt\\varepsilon\\,T_\\varepsilon\\to\\kappa^*/2$ (numerical)'),
                        Line2D([], [], color=BLUE, lw=.8, label='diagonal'), Line2D([], [], ls='', marker='s', mfc='w', mec=INK, ms=5, label='touch point $(\\bar z,\\bar z)$')],
               loc='lower center', ncol=2, columnspacing=.8, handlelength=1.8, labelspacing=.3, fontsize=7.2, bbox_to_anchor=(.5, -.005))
    F.save(fig, 'delay.pdf'); return info

# ---------------------------------------------------------------- supplement: covering progress
def fig_cover():
    """Cumulative shares: the UNION lines of cover_volume_r2..r5.log (exact to the printed digits); after pass 1 there is no union
    log, so that value is the sum of the first two per-pass shares in cover_volume_r5.log (each rounded to 4 decimals)."""
    txt = open(os.path.join(LOGS, 'cover_volume_r5.log')).read()
    sh = [float(v) for v in re.findall(r'admissible share ([0-9.]+)', txt.split('UNION')[0])]; assert len(sh) == 6
    un = {k: float(re.search(r'UNION boxes [0-9]+ admissible share ([0-9.]+)', open(os.path.join(LOGS, 'cover_volume_r%d.log' % k)).read()).group(1)) for k in (2, 3, 4, 5)}
    cum = np.array([sh[0], sh[0] + sh[1], un[2], un[3], un[4], un[5]]); assert np.abs(cum - np.cumsum(sh)).max() < 3e-4
    unc = 1 - cum; info = dict(certified=[round(100*v, 2) for v in cum], uncertified=[round(100*v, 2) for v in unc])
    nb = np.array([int(v) for v in re.findall(r'boxes ([0-9]+) admissible', txt.split('UNION')[0])]); assert len(nb) == 6 and nb.sum() == 1831005
    info['boxes per pass'] = nb.tolist(); info['points gained per pass'] = [round(100*v, 2) for v in np.diff(cum)]
    for f in ('manuscript_iop/main.aux', 'manuscript/NONLINEARITY_MANUSCRIPT.aux'):   # the annotation below names Prop. 9.18
        assert re.search(r'\\newlabel\{prop:Kcfull\}\{\{9\.18\}', open(os.path.join(LOGS, '..', f)).read()), f
    fig = plt.figure(figsize=(W, 2.5)); b = fig.add_axes([.09, .2, .4, .72]); c = fig.add_axes([.615, .2, .365, .72])
    lab = ['first\nrun', 'pass\n1', 'pass\n2', 'pass\n3', 'pass\n4', 'pass\n5']; x = np.arange(6)
    b.semilogy(x, 100*unc, 'o-', color=INK, lw=.9, ms=4.2, mfc='w'); b.set_xticks(x); b.set_xticklabels(lab, fontsize=7.5); b.set_ylim(.25, 50)
    for k in x: b.text(k + (.14 if k < 5 else -.2), 100*unc[k]*(1.18 if k < 5 else 1.0), '%.2f' % (100*unc[k]), fontsize=7.5, ha='left' if k < 5 else 'right', va='bottom' if k < 5 else 'center')
    b.annotate('wider search\nfor constants', (4, 100*unc[4]), (2.75, .55), fontsize=6.8, ha='center', va='center', arrowprops=dict(arrowstyle='-', lw=.5, color='#555555'))
    b.annotate('Prop. 9.18\n(sharper condition)', (5, 100*unc[5]), (4.85, 6.5), fontsize=6.8, ha='center', va='center', arrowprops=dict(arrowstyle='-', lw=.5, color='#555555'))
    b.set_yticks([.5, 1, 5, 10, 25]); b.set_yticklabels(['$0.5$', '$1$', '$5$', '$10$', '$25$']); b.minorticks_off(); b.set_xlim(-.4, 5.4)
    b.set_ylabel('not certified (\\%, log scale)', labelpad=2); b.set_title('(a) after each pass', pad=4)
    cb = np.cumsum(nb); c.loglog(cb, 100*unc, 'o-', color=INK, lw=.9, ms=4.2, mfc='w')
    for k in x: c.text(cb[k]*1.18, 100*unc[k]*1.06, ['first run', 'pass 1', 'pass 2', 'pass 3', 'pass 4', 'pass 5'][k], fontsize=7, ha='left', va='bottom')
    c.set_xlim(1e4, 6e6); c.set_ylim(.25, 50); c.minorticks_off(); c.set_xticks([1e4, 1e5, 1e6]); c.set_xticklabels(['$10^4$', '$10^5$', '$10^6$']); c.set_yticks([.5, 1, 5, 10, 25]); c.set_yticklabels(['$0.5$', '$1$', '$5$', '$10$', '$25$'])
    c.set_ylabel('not certified (\\%, log scale)', labelpad=2); c.set_xlabel('certified boxes so far (log scale)', labelpad=1); c.set_title('(b) against the boxes certified', pad=4)
    F.save(fig, 'cover.pdf'); return info

# ---------------------------------------------------------------- supplement: numerical delay convergence
def fig_delay_conv():
    """(a) distance of sqrt(eps) T_eps to its limit, log-log.  (b) gap between the start (0.4102285,0.55) and the centre, against the
    leading term (kappa*/pi) nu sqrt(b/eps) of the diagonal passage time from a base point nu below zbar.  nu and b are recomputed
    here (nu: where the eps = 0 orbit of that start settles onto the diagonal; b = -R''/2, kappa* by bkap()).  The log has 6 decimals, so gaps carry +-1e-6."""
    txt = open(os.path.join(LOGS, 'half_delay_ext.log')).read()
    rows = re.findall(r'eps=([0-9.e-]+)\s+diag_low=([0-9.]+)\s+centre=([0-9.]+)\s+(?:nontangential|nearcurve)=([0-9.]+)\s+diag_high=([0-9.]+)', txt); assert len(rows) == 6
    E = np.array([float(r[0]) for r in rows]); V = np.array([[float(v) for v in r[1:]] for r in rows])
    sig, Cs = F.touch_values(); M0 = Model('power', .25, .5, 1., .35, C=Cs); Rt = lambda z: Cs - M0.D(z)/(.25*.5**.25*z**.5)
    _, b2, kap = bkap()
    sol = solve_ivp(lambda t, q: M0.F(q), (0, 2000), [lg(.4102285), lg(.55)], method='LSODA', rtol=1e-12, atol=1e-14); nu = float(sig - ex(sol.y[:, -1:]).min())
    fig = plt.figure(figsize=(W, 3.0)); a = fig.add_axes([.085, .39, .23, .53]); r = fig.add_axes([.405, .39, .23, .53]); c = fig.add_axes([.785, .39, .2, .53])
    lim = [kap, kap/2, kap/2, 0.]
    S = [('diagonal $(0.05,0.05)$; reference: its limit $\\kappa^*$', 'o', '-', 0, BLUE), ('centre $(\\bar z,\\bar z)$; reference: its limit $\\kappa^*/2$', 's', (0, (4, 2)), 1, INK),
         ('$(0.4102285,0.55)$; reference: $\\kappa^*/2$, not its limit', '^', (0, (1, 1.2)), 2, RED), ('diagonal $(0.5,0.5)$; reference: its limit $0$', 'D', (0, (6, 2, 1, 2)), 3, AMBER)]
    for l, mk, ls, j, col in S:
        a.loglog(E, np.abs(V[:, j] - lim[j]), marker=mk, ls=ls, color=col, lw=.9, ms=3.4, mfc='w', mew=.8, label=l)
        if j < 3: r.semilogx(E, (V[:, j] - lim[j])/np.sqrt(E), marker=mk, ls=ls, color=col, lw=.9, ms=3.4, mfc='w', mew=.8)
    a.loglog(E, 4e2*np.sqrt(E), color='#888888', lw=.6, ls=(0, (1, 1.5))); a.text(3e-5, 4e2*math.sqrt(3e-5)*.42, '$\\propto\\varepsilon^{1/2}$', fontsize=7.5, color='#555555', ha='center', va='top')
    for q in (a, r, c): q.set_xlim(2e-3, 5e-9); q.minorticks_off(); q.set_xticks([1e-3, 1e-5, 1e-7]); q.set_xticklabels(['$10^{-3}$', '$10^{-5}$', '$10^{-7}$']); q.set_xlabel('$\\varepsilon=C-C^*$', labelpad=1); q.tick_params(labelsize=7.5)
    a.set_ylim(3e-2, 2000); a.set_yticks([.1, 1, 10, 100]); a.set_yticklabels(['$0.1$', '$1$', '$10$', '$100$'])
    a.set_ylabel('$|\\sqrt\\varepsilon\\,T_\\varepsilon-\\text{reference}|$', labelpad=3); a.set_title('(a) distance to the reference', pad=4, fontsize=9)
    resc = {S[k][0]: [round(float(v), 1) for v in (V[:, k] - lim[k])/np.sqrt(E)] for k in range(4)}
    r.set_ylim(480, 710); r.set_yticks([500, 550, 600, 650, 700]); r.set_ylabel('$(\\sqrt\\varepsilon\\,T_\\varepsilon-\\text{ref.})/\\sqrt\\varepsilon$', labelpad=2, fontsize=8.5); r.set_title('(b) distance $/\\sqrt\\varepsilon$', pad=4, fontsize=9)
    hi = (V[:, 3] - lim[3])/np.sqrt(E); r.text(.04, .96, 'diagonal $(0.5,0.5)$:\n$%.0f\\to%.0f$,\noff scale' % (hi[0], hi[-1]), transform=r.transAxes, fontsize=7, ha='left', va='top', color=AMBER)
    gap = V[:, 2] - V[:, 1]; pred = kap/math.pi*nu*np.sqrt(b2/E)
    c.loglog(E, pred, color=INK, lw=.9, label='$(\\kappa^*/\\pi)\\,\\nu\\sqrt{b/\\varepsilon}$,\n$\\nu=%.2f\\times10^{-8}$' % (nu*1e8))
    pos = gap > 0; c.loglog(E[pos], gap[pos], '^', color=RED, ms=3.8, mfc='w', mew=.9, label='computed gap $>0$'); c.loglog(E[~pos], -gap[~pos], '^', color=RED, ms=3.8, mfc=RED, label='$-$gap, where gap $<0$')
    c.set_xlim(2e-3, 5e-9); c.minorticks_off(); c.set_xticks([1e-3, 1e-5, 1e-7]); c.set_xticklabels(['$10^{-3}$', '$10^{-5}$', '$10^{-7}$'])
    c.set_ylim(1e-5, 3e-2); c.set_yticks([1e-4, 1e-3, 1e-2]); c.set_yticklabels(['$10^{-4}$', '$10^{-3}$', '$10^{-2}$'])
    c.set_ylabel('difference in $\\sqrt\\varepsilon\\,T_\\varepsilon$', labelpad=1); c.set_title('(c) gap to the centre', pad=4, fontsize=9)
    c.legend(loc='upper right', bbox_to_anchor=(1.03, -.25), fontsize=6.8, handlelength=1.6, labelspacing=.25, borderaxespad=.2, frameon=False)
    fig.legend(handles=a.get_lines()[:4], loc='lower left', ncol=1, bbox_to_anchor=(.0, .0), fontsize=7, handlelength=2.2, columnspacing=1.0, labelspacing=.3)
    F.save(fig, 'delay_conv.pdf')
    return dict(rescaled=resc, kappa=kap, b=b2, nu=nu, gap=[round(g, 6) for g in gap], predicted=[round(float(v), 6) for v in pred], ratio=[round(float(g/v), 3) for g, v in zip(gap, pred)], values={float(e): list(v) for e, v in zip(E, V)})

if __name__ == '__main__':
    import scipy, mpmath, matplotlib
    print('python %s, numpy %s, scipy %s, matplotlib %s, mpmath %s' % (sys.version.split()[0], np.__version__, scipy.__version__, matplotlib.__version__, mpmath.__version__))
    which = sys.argv[1:] or ['fig_negC', 'fig_delay', 'fig_cover', 'fig_delay_conv']
    for n in which:
        print(n)
        for k, v in globals()[n]().items(): print('   %s: %s' % (k, v))
