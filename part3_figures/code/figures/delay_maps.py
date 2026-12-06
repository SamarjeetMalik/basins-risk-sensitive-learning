"""Numerical data for the delay-map figures (figures_extra.py): the worked example of Section 10 (gamma = 1/4, rho = 1/2, eta = 1,
tau = 0.35, S = 1) at C = C* + eps.  Same model, integrator and exit rule as code/half_delay_ext.py and Figure fig:delay(c):
LSODA in logits, exit when min p >= m1 = 0.95; here rtol 1e-10, atol 1e-12.

  map     sqrt(eps) T_eps on an n x n grid of starts in [0.02, 0.98]^2 (symmetric, so only p1 <= p2 is integrated),
          eps = 1e-4, 1e-6, 1e-8, n = 161.
  map2    the same at eps = 1e-2, 1e-3 (added 6 Dec, round-6 figure audit: at 1e-6 and 1e-8 the layer is too thin to see).
  art     the same at eps = 1e-6 on a finer grid (n = 401), for the cover-art render only.
  cut     sqrt(eps) T_eps along the vertical line p1 = 0.4102285 through the boundary, at heights h + d with h = 0.5500000352
          (the eps = 0 boundary height found by bisection in figures_new.fig_delay) and d = x sqrt(eps), x in [-8, 8],
          eps = 1e-4 ... 1e-8.  Also nu(d) at eps = 0 (where the orbit settles on the diagonal, below zbar), for small d < 0.
  movie   p(t) for a 41 x 41 grid of starts at eps = 1e-4, 240 frames in sqrt(eps) t from 0 to 1.25 kappa*.
Numerical evidence only.   Run: python -B delay_maps.py <map|art|cut|movie>   (writes ../../logs/derived/delay_<what>.npz)"""
import os, sys, math, time, numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from model import Model
DER = os.path.join(HERE, '..', '..', 'logs', 'derived')
CS = 0.504884544874853; ZB = 0.4797593009364421; KAP = 115.3844618; M1 = .95; H = 0.5500000352
lg = lambda p: math.log(p/(1-p)); ex = lambda t: 1/(1+np.exp(-t))

def T(args):
    eps, p, q = args
    if min(p, q) >= M1: return 0.
    M = Model('power', .25, .5, 1., .35, C=CS+eps); lo = lg(M1)
    ev = lambda t, th: min(th) - lo; ev.terminal = True; ev.direction = 1
    s = solve_ivp(lambda t, th: M.F(th), (0, 60*KAP/math.sqrt(eps)), [lg(p), lg(q)], method='LSODA', events=ev, rtol=1e-10, atol=1e-12)
    return s.t_events[0][0]*math.sqrt(eps) if len(s.t_events[0]) else np.nan

def grid(n, epss, name):
    v = np.linspace(.02, .98, n); I, J = np.triu_indices(n)          # p1 = v[I] <= p2 = v[J]
    out = {}
    for e in epss:
        t0 = time.time()
        with Pool(10) as P: r = P.map(T, [(e, v[i], v[j]) for i, j in zip(I, J)], chunksize=64)
        A = np.full((n, n), np.nan); A[J, I] = r; A[I, J] = r                # A[row = p2 index, col = p1 index]
        out['eps_%g' % e] = A; print(name, e, 'done in %.0f s, nan %d, min %.4f max %.4f' % (time.time()-t0, np.isnan(A).sum(), np.nanmin(A), np.nanmax(A)), flush=True)
    np.savez_compressed(os.path.join(DER, 'delay_%s.npz' % name), v=v, **out)

def nu_of(d):
    M = Model('power', .25, .5, 1., .35, C=CS)
    s = solve_ivp(lambda t, th: M.F(th), (0, 4000), [lg(.4102285), lg(H + d)], method='LSODA', rtol=1e-12, atol=1e-14)
    P = ex(s.y[:, -1]); return ZB - P.min(), .5*math.log(P.max()/P.min())

def cut():
    xs = np.linspace(-8, 8, 65); E = [1e-4, 1e-5, 1e-6, 1e-7, 1e-8]; out = dict(x=xs, eps=np.array(E))
    with Pool(10) as P:
        for e in E:
            r = P.map(T, [(e, .4102285, H + x*math.sqrt(e)) for x in xs]); out['eps_%g' % e] = np.array(r); print('cut', e, flush=True)
        D = -np.logspace(-7, -3, 9); r = P.map(nu_of, list(D)); out['nu_d'] = D; out['nu'] = np.array([a for a, _ in r]); out['nu_s'] = np.array([b for _, b in r])
    print('nu/|d|:', out['nu']/np.abs(D), 'end s:', out['nu_s'])
    np.savez_compressed(os.path.join(DER, 'delay_cut.npz'), **out)

def traj(args):
    eps, p, q, ts = args
    M = Model('power', .25, .5, 1., .35, C=CS+eps)
    s = solve_ivp(lambda t, th: M.F(th), (0, ts[-1]), [lg(p), lg(q)], method='LSODA', t_eval=ts, rtol=1e-9, atol=1e-11)
    return ex(s.y)

def movie():
    eps = 1e-4; n = 41; v = np.linspace(.03, .97, n); ts = np.linspace(0, 1.25*KAP, 240)/math.sqrt(eps)
    with Pool(10) as P: r = P.map(traj, [(eps, a, b, ts) for b in v for a in v])
    np.savez_compressed(os.path.join(DER, 'delay_movie.npz'), v=v, ts=ts*math.sqrt(eps), P=np.array(r)); print('movie done', flush=True)

if __name__ == '__main__':
    w = sys.argv[1]
    if w == 'map': grid(161, [1e-4, 1e-6, 1e-8], 'map')
    elif w == 'map2': grid(161, [1e-2, 1e-3], 'map2')      # larger eps, where the layer is wide enough to see
    elif w == 'art': grid(401, [1e-6], 'art')
    elif w == 'cut': cut()
    elif w == 'movie': movie()
