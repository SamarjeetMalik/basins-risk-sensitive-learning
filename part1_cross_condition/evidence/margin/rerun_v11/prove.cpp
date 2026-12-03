// audit_v11: independent computer proof of everything Theorem thm:margin needs from computation when gamma <= 0.95.  Own interval arithmetic (iv.hpp), formulas (eval.hpp), charts and split points.
// The constants here are NOT the paper's: g1 = 1/8, omega_0 = 13/128, eta_0 = 5/64, s_0 = 27/64, far limit 6 (gamma <= 1/2);  eta_0 = 1/4, far limit 5/4 (gamma >= 1/2);
// strip: e = eta/l <= 3.14, D = 1.34, U = 2.5, and ONE bound for far points (weighted AM-GM, no cases):
//   H^g T1/a^2 + g H^-k T2 >= k^-k T2^g (T1/a^2)^k >= T2^g (T1/a^2)^k  for every H > 0, if T1, T2 >= 0.
// "NS" = [T < 0].  Statements below are for 0 < gamma, 0 < eta <= 1, 0 < rho < 1, s in (0,1), F_R(s) > 0, C = R_tau(s).  om = rho/eta^2, v = (1-s)/(eta s).
// K1   gamma in [0,1/2], tau in [0,1/2], om + v^2 <= 1/16: NS.                                   (gamma, eta, b, phi): v = b phi, om = b^2 (1-phi^2)
// M8   gamma in [0,1/8], tau in [0,1/2], om <= om_0, om + v^2 >= 1/16: NS.                        (gamma, tau, om, N, th): eta = N(1-th), 1-s = N th
// MM   gamma in [1/8,1/2], the same, except where eta <= eta_0 and u = (1-s)/eta >= 6 (the far bound covers the whole set there).
//      [M8, MM and K1 need no relation between om and tau, so they serve both rho < tau eta^2 and the strip.]
// (NS is proved by T < 0, or by E_R > 0 when gamma <= 1/2, since F_R > 0.)
// S0   gamma in [0,1/8], om_0 <= om <= tau, and eta <= eta_0 or s <= s_0: NS.                      (gamma, tau, w, N, th): om = om_0 + (tau-om_0) w
// A,a  gamma in [0,1/8], om_0 <= om <= tau, eta >= eta_0, s >= s_0: NS or X/(Sg) > 1/32 at low = s p, high = 1-(1-s)c.          [A: x = low; a: y = low]
// E,e  same parameters: NS or X/(Sg) > 1/32 at s_0 <= low <= high <= s: high = s-(s-s_0)p, low = high-(high-s_0)q.
// B,b  gamma in [1/8,1/2], om_0 <= om <= tau, eta >= eta_0: NS or X/(Sg) > 1/32 at low = s p, high = 1-(1-low)c  (all low <= s).
// C,c  gamma in [1/8,1/2], om_0 <= om <= tau, eta <= eta_0, u = (1-s)/eta <= 6: NS or ... with max(alpha,beta) = 6-(6-u)p, the other = max*q.
// K2   gamma in [1/2,0.95], om <= k/4, v <= 0.3 k: NS.  (It contains the paper's corner om <= k/4, u <= k/4, since s >= 0.875.)  (gamma, eta, b, phi)
// H,h  gamma in [1/2,0.95], om = tau w, eta >= 1/4, outside that corner: NS or X/(Sg) > k/4 at low = s p, high = 1-(1-low)c.
// J,j  gamma in [1/2,0.95], om = tau w, eta <= 1/4, outside that corner, u <= 5/4: NS or X/(Sg) > k/4 with max(alpha,beta) = 5/4-(5/4-u)p, the other = max*q.
// Strip: gamma in [0,3/32], tau in [0,1/2], tau e^2 <= 1, e l <= 1, l^2 (1 - tau e^2) <= 0.0345, l = sqrt(rho) <= 0.74, e <= 3.14 (om >= om_0), z = (1-s)/l:
// S    z >= 1.3375: NS.                                                                           (gamma, tau, e, N, th): l = N(1-th), 1-s = N th, th >= 0.5722
// R,r  z <= D: NS or X/(Sg) > 1/32 for both 1-x, 1-y in [l z, l D]: max = z+(D-z)p, min = z+(max-z)q.
// P,p  z <= D, low coordinate 1-l alpha, alpha in [0,U], z = t min(alpha,D), high = 1-l z c: NS or X.       (gamma, tau, e, l, alpha, t, c)
// Q,q  low coordinate 1-a, l = r a, r <= 1/U, high = 1-l z c: NS or X by the AM-GM bound.                      (gamma, tau, e, a, r, z, c)
// Upper-case letter: x is the smaller coordinate (x = low; alpha = the larger).  Lower-case: y is.  (So case names are passed as e.g. A and A2.)
// Usage: prove CASE [threads] [marginfactor] [maxmillions] [gammalo gammahi]
#include "eval.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
static const double OM0 = 13.0/128, ET0 = 5.0/64, S0_ = 27.0/64, UL = 6, ETH = 0.25, UH = 1.25, EM = 3.14, DD = 1.34, UU = 2.5, GMAX = 0.95, LM = 0.74, GAP = 0.0345, TH0 = 0.5722;
static int RULE = getenv("RULE") ? atoi(getenv("RULE")) : 1;                                   // how to choose the cut (does not affect correctness)
static double MF = 1.0;                                                                       // margin factor (1 = the theorem's margin)
enum { OPEN = 0, EMPTY = 1, NS = 2, XM = 3, COOP = 4, FNEG = 5 };
struct Box { double l[7], h[7]; int dep; double ns, xm; };
struct Res { int code; double ns, xm; };
static std::string CASE; static int DIM; static bool SWAP; static char C0;
static inline I marg(const I& k, bool hi) { return hi ? I(0.25)*k*I(MF) : I(1.0/32)*I(MF); }
static inline double npow(double Nh, I k) { return std::min(ex((I(2)*I(std::max(k.l, 0.0))*lnI(I(std::min(std::max(Nh, 1e-280), 1.0)))).h, true), 1.0); } // >= N^(2k) for N <= 1
static Res ev(const double* L, const double* H) {
  I z[7]; for (int i = 0; i < DIM; i++) z[i] = I(L[i], H[i]);
  Res R{OPEN, -INF, -INF}; Par p; p.g = z[0]; p.k = cl(I(1) - p.g, 0, 1); const I& k = p.k;
  if (C0 == 'K') {                                                                            // both corners: coordinates (gamma, eta, b, phi)
    I eta = z[1], b = z[2], f = z[3], v = b*f, c = at0(I(1) - sq(f)), om = sq(b)*c;
    if (CASE == "K2") { double k4 = up(k.h/4), kv = up(0.3*k.h); if (om.l > k4 || v.l > kv) { R.code = EMPTY; return R; } om.h = std::min(om.h, k4); v.h = std::min(v.h, kv); }
    I e1 = at0(I(1) - eta), M = I(1) - eta*om, a1 = b*(b + I(2)*f), a2 = b*(b + f);
    I br = c + I(2)*(k*((eta*v)*c)) + (I(1) - I(2)*k)*sq(f);                                   // (a3 + 2k eta om v - 2k v^2)/b^2
    I bg = b.l > 0 ? pw(b, p.g) : I(0.0, std::max(ex((p.g*lnI(I(std::max(b.h, 1e-280)))).h, true), 0.0));   // b^gamma in [0, sup]; b <= 1
    I c13 = I(2)*(k*((M + e1*v)*(I(1) + v))) - e1*a1 - bg*pw(b + I(2)*f, I(1) + k)*br, c2 = k*((v + M)*(I(2)*v + I(1))) - a2;
    R.ns = std::min(c13.l, c2.l); if (R.ns > 0) R.code = NS; return R; }
  p.tau = z[1]; bool lohi = (C0 == 'H' || C0 == 'J'), strip = (C0 == 'S' || C0 == 'R' || C0 == 'P' || C0 == 'Q') && CASE != "S0";
  I x, y, a, b; double cf = 0; bool points = true;                                            // cf: lower bound of s^(2k-1) (xy)^(-k)
  I z5 = DIM > 5 ? z[5] : I(0.0), z6 = DIM > 6 ? z[6] : I(0.0);
  if (strip) {
    I e = z[2], l; p.h = e; p.r = I(1);
    if (C0 == 'S') { I N = z[3], th = z[4], u = at0(I(1) - th); l = N*u; p.N = N; p.h = e*u; p.r = sq(u); p.d = th; points = false; }
    else if (C0 == 'R') { l = z[3]; p.N = l; p.d = z[4]; }
    else if (C0 == 'P') { l = z[3]; p.N = l; I al = z[4], t = z[5]; p.d = t*I(std::min(al.l, DD), std::min(al.h, DD)); }
    else { l = z[4]*z[3]; p.N = l; p.d = z[5]; }
    I te = p.tau*sq(e), el = e*l, dl = p.N*p.d; p.rho = sq(l);
    if (te.l > 1 || el.l > 1 || l.l > LM || (p.rho*at0(I(1) - te)).l > GAP || dl.l > 1) { R.code = EMPTY; return R; }
    p.N = C0 == 'S' ? p.N : cl(p.N, 0, LM); p.rho = cl(p.rho, 0, 1); p.eta = cl(el, 0, 1); p.s = cl(I(1) - dl, 0, 1);
    if (C0 == 'R') { I zz = p.d, D(DD), mx = cl(zz + at0(D - zz)*z5, 0, DD), mn = cl(zz + at0(mx - zz)*z6, 0, DD); a = mx; b = mn; }
    if (C0 == 'P') { a = z[4]; b = p.d*z6; if ((p.N*a).l > 1) { R.code = EMPTY; return R; } }
    if (C0 == 'R' || C0 == 'P') { if (SWAP) std::swap(a, b); x = cl(I(1) - p.N*a, 0, 1); y = cl(I(1) - p.N*b, 0, 1); }
  } else {
    I om, eta, dl; 
    if (C0 == 'M') { om = z[2]; }
    if (CASE == "S0" || C0 == 'M') {
      if (C0 == 'S') om = cl(I(OM0) + at0(p.tau - I(OM0))*z[2], OM0, 0.5);
      I N = z[3], th = z[4], u = at0(I(1) - th); eta = N*u; dl = N*th; if (eta.l > 1 || dl.l > 1) { R.code = EMPTY; return R; }
      p.N = N; p.h = u; p.r = om*sq(u); p.d = th; p.eta = cl(eta, 0, 1); p.s = cl(I(1) - dl, 0, 1); points = false;
      if (CASE == "MM" && eta.h < ET0 && th.l >= 0.8572) { R.code = EMPTY; return R; }              // 0.8572/0.1428 > 6
      if (C0 == 'M' && u.l > 0 && p.s.l > 0) { I v = th/(u*p.s); if ((om + sq(v)).h < 0.0625) { R.code = EMPTY; return R; } }
      if (C0 == 'S' && p.eta.l > ET0 && p.s.l > S0_) { R.code = EMPTY; return R; }
    } else {
      om = lohi ? cl(p.tau*z[2], 0, 0.5) : cl(I(OM0) + at0(p.tau - I(OM0))*z[2], OM0, 0.5); eta = z[3]; p.eta = eta;
      if (C0 == 'C' || C0 == 'J') {                                                           // eta units
        double U = C0 == 'C' ? UL : UH; I u = z[4]; p.N = eta; p.h = I(1); p.r = om; p.d = u; dl = eta*u; if (dl.l > 1) { R.code = EMPTY; return R; } p.s = cl(I(1) - dl, 0, 1);
        I mx = cl(I(U) - at0(I(U) - u)*z5, 0, U), mn = mx*z6; a = mx; b = mn; if ((eta*mx).l > 1) { R.code = EMPTY; return R; }
        if (SWAP) std::swap(a, b); x = cl(I(1) - eta*a, 0, 1); y = cl(I(1) - eta*b, 0, 1); cf = 1;          // low <= s, so s^(2k-1)(xy)^-k >= s^(k-1) = s^-g >= 1
        if (C0 == 'J' && om.h <= dn(k.l/4) && p.s.l > 0 && (u/p.s).h <= dn(0.3*k.l)) { R.code = EMPTY; return R; }
      } else {                                                                                // also N = eta (with N = 1 the bounds are much wider: see old/prove_v3.cpp)
        I s = z[4], low, ilow, ihigh, high; dl = cl(I(1) - s, 0, 1); p.N = eta; p.h = I(1); p.r = om; p.s = s; p.d = dl/eta;
        if (C0 == 'E') { I S(S0_); high = cl(s - at0(s - S)*z5, 0, 1); low = cl(high - at0(high - S)*z6, 0, 1); ihigh = cl(dl + at0(s - S)*z5, 0, 1); ilow = cl(ihigh + at0(high - S)*z6, 0, 1);
          double sp = std::min(std::max(s.l, 1e-280), 1.0); cf = std::max(dn(ml(std::max(pw(I(sp), at0(I(2)*k - I(1))).l, 0.0), std::max(pw(I(std::min(std::max((x = low*high).h, 1e-280), 1.0)), -k).l, 0.0))), 0.0); }
        else { low = cl(s*z5, 0, 1); ilow = cl(dl + s*at0(I(1) - z5), 0, 1); 
          ihigh = C0 == 'A' ? cl(dl*z6, 0, 1) : cl(ilow*z6, 0, 1); high = cl(I(1) - ihigh, 0, 1);
          double sp = std::min(std::max(s.h, 1e-280), 1.0), wp = std::min(std::max((z5*high).h, 1e-280), 1.0);    // s^(2k-1)(s w high)^-k = s^-g (w high)^-k
          cf = std::max(dn(ml(std::max(pw(I(sp), -p.g).l, 0.0), std::max(pw(I(wp), -k).l, 0.0))), 0.0); }
        x = low; y = high; a = ilow/eta; b = ihigh/eta; if (SWAP) { std::swap(x, y); std::swap(a, b); }
        if (C0 == 'H') { I v = p.d/s; if (om.h <= dn(k.l/4) && s.l > 0 && v.h <= dn(0.3*k.l)) { R.code = EMPTY; return R; } }
      } }
    p.rho = cl(sq(p.eta)*om, 0, 1); }
  Dia D = dia(p); R.ns = std::max(-D.Tu, D.El);
  if (R.ns > 0) { R.code = NS; return R; }
  if (!points) return R;
  if (D.Fu <= 0) { R.code = FNEG; return R; }
  I m = marg(k, lohi);
  if (C0 == 'Q') {
    I aa = z[3], rr = z[4], zc = p.d*z6, e = z[2], xl = cl(I(1) - aa, 0, 1), o = cl(I(1) - p.N*zc, 0, 1);      // Q_j = a l * qh_j
    I q3 = at0(rr*(xl*o) + zc), big = e*o, sm = e*(rr*(zc*xl)), q2 = q3 + (SWAP ? sm : big), q1 = q2 + (SWAP ? big : sm);
    I e1 = I(1) - p.eta; double kl = k.l;
    auto one = [&](I q, double A, I ex_) -> double { double Hq = std::max(q.h, 1e-280); if (A >= 0) return dn(ml(A, pw(I(Hq), ex_).l)); if (!(q.l > 1e-280)) return -INF; return dn(ml(A, pw(I(q.l), ex_).h)); };
    I m1 = -(I(1) + k), m0 = -k;
    double T1 = mixlo(p.tau, dn(one(q1, (k*(I(1) - sq(e))).l, m1) + one(q3, kl, m1)), one(q2, kl, m1));
    double T2 = mixlo(p.tau, dn(one(q1, (e1 + p.rho - p.eta).l, m0) + one(q3, 1.0, m0)), one(q2, std::max((e1 + p.rho).l, 0.0), m0));
    if (T1 > 0 && T2 > 0) { I t = p.g*lnI(I(T2)) + k*(lnI(I(T1)) - I(2)*lnI(I(std::max(aa.h, 1e-280)))); R.xm = dn(ex(t.l, false) - m.h); }
    else R.xm = std::min(T1, T2) == -INF ? -INF : std::min(std::min(T1, T2), 0.0) - 1;
    if (R.xm > 0) R.code = XM; return R; }
  Qs q = qs(p, x, y, a, b); double X = xlo(p, q);
  double ct = (strip || !(D.Fl > 0)) ? 0.0 : std::max(dn(ml(dn(ml(dn(ml(p.g.l, p.N.l)), D.Fl)), cf)), 0.0);
  double th = up(m.h*npow(p.N.h, k));                                                          // X/(S gamma) = N^(-2k) X^
  R.xm = dn(dn(X + ct) - th); if (R.xm > 0) { R.code = XM; return R; }
  if (!strip) {                                                                                // X/(S gamma) >= Q1^-k [g (1+rho-eta) + k (rho - tau eta^2)/Q1], Q1 <= 1, C > 0
    I cc = p.g*(I(1) - p.eta + p.rho) - m + (k*(p.r - p.tau*sq(p.h)))*rec(q.q1); if (cc.l > 0) R.code = COOP; }
  return R; }

static std::vector<Box> pool; static std::mutex mu; static std::atomic<long long> nev(0), nb(0); static long long cnt[6], depc[400]; static std::atomic<bool> stop(false); static long long maxev;
static int active = 0; static double openl[7], openh[7]; static long long nopen = 0;
static void note_open(const Box& B) { for (int i = 0; i < DIM; i++) { openl[i] = nopen ? std::min(openl[i], B.l[i]) : B.l[i]; openh[i] = nopen ? std::max(openh[i], B.h[i]) : B.h[i]; } nopen++; }
static double W0[7];
static double gain(double p, double a, double b) {                                             // average improvement of a score, relative to how far the parent is from 0
  if (p == -INF) return 1e3*((a > -INF) + (b > -INF)); a = std::min(a, 0.0); b = std::min(b, 0.0); if (a == -INF || b == -INF) return 0; return (0.5*(a + b) - p)/std::max(-p, 1e-300); }
static void worker() {
  std::vector<Box> st; long long c[6] = {0}, dc[400] = {0}, e = 0; 
  for (;;) {
    if (st.empty()) { mu.lock(); if (!pool.empty()) { size_t m = std::min<size_t>(pool.size(), 8); for (size_t i = 0; i < m; i++) { st.push_back(pool.back()); pool.pop_back(); } active++; mu.unlock(); }
      else { bool done = active == 0; mu.unlock(); if (done || stop) break; std::this_thread::sleep_for(std::chrono::milliseconds(2)); continue; } }
    while (!st.empty()) {
      Box B = st.back(); st.pop_back(); nb++;
      if (stop || B.dep > 300) { mu.lock(); note_open(B); mu.unlock(); continue; }
      double best = -1; int bj = -1; Box b1 = B, b2 = B; Res r1b, r2b; double wm = 0; int wj = 0;
      for (int j = 0; j < DIM; j++) { double w = (B.h[j] - B.l[j])/W0[j]; if (w > wm) { wm = w; wj = j; } }
      bool force = RULE != 1 && B.dep % 8 == 7, useX = B.dep & 1;
      if (RULE) { // cut the dimension whose collapse to its midpoint helps the chosen score most
        int cj = wj; double bs = useX ? B.xm : B.ns, bb = bs; if (!force || RULE == 2) for (int j = 0; j < DIM; j++) { if ((B.h[j] - B.l[j])/W0[j] < 1e-4*wm) continue; Box c = B; c.l[j] = c.h[j] = 0.5*(B.l[j] + B.h[j]); Res q = ev(c.l, c.h); e++;
          double v = q.code == EMPTY || q.code == FNEG ? INF : useX ? (q.code == COOP ? INF : q.xm) : q.ns; if (useX && q.code == NS) v = std::max(v, 0.0); if (v > bb + 1e-9) { bb = v; cj = j; } }
        bj = cj; double m = 0.5*(B.l[bj] + B.h[bj]); if (!(m > B.l[bj] && m < B.h[bj])) bj = -1; else { b1.h[bj] = m; b2.l[bj] = m; r1b = ev(b1.l, b1.h); r2b = ev(b2.l, b2.h); e += 2; } }
      else
      for (int j = 0; j < DIM; j++) {
        if (force && j != wj) continue; if ((B.h[j] - B.l[j])/W0[j] < 1e-5*wm) continue;
        Box c1 = B, c2 = B; double m = 0.5*(B.l[j] + B.h[j]); if (!(m > B.l[j] && m < B.h[j])) continue; c1.h[j] = m; c2.l[j] = m; Res r1 = ev(c1.l, c1.h), r2 = ev(c2.l, c2.h); e += 2;
        double v = (r1.code != OPEN && r2.code != OPEN) ? 1e9 : 0;
        if (v == 0) { double n1 = r1.code ? 0 : r1.ns, n2 = r2.code ? 0 : r2.ns, x1 = r1.code ? 0 : r1.xm, x2 = r2.code ? 0 : r2.xm;
          double ga = gain(B.ns, n1, n2), gb = gain(B.xm, x1, x2); v = (useX ? gb + 1e-3*ga : ga + 1e-3*gb) + 1e-6*(B.h[j] - B.l[j])/W0[j]/wm + ((r1.code != OPEN) + (r2.code != OPEN))*0.3; }
        if (v > best) { best = v; bj = j; b1 = c1; b2 = c2; r1b = r1; r2b = r2; } }
      if (bj < 0) { mu.lock(); note_open(B); mu.unlock(); continue; }
      b1.dep = b2.dep = B.dep + 1; 
      for (int t = 0; t < 2; t++) { Box& b = t ? b2 : b1; Res& r = t ? r2b : r1b; if (r.code != OPEN) { c[r.code]++; dc[b.dep]++; } else { b.ns = r.ns; b.xm = r.xm; st.push_back(b); } }
      if (e > 20000) { nev += e; e = 0; if (nev > maxev) stop = true; }
      if (st.size() > 4 && (nb & 63) == 0) { mu.lock(); if (pool.size() < 64) { size_t m = st.size()/2; for (size_t i = 0; i < m; i++) pool.push_back(st[i]); st.erase(st.begin(), st.begin() + m); } mu.unlock(); }
    }
    mu.lock(); active--; mu.unlock(); }
  mu.lock(); nev += e; for (int i = 0; i < 6; i++) cnt[i] += c[i]; for (int i = 0; i < 400; i++) depc[i] += dc[i]; mu.unlock(); }

static bool setup(const std::string& cs, std::vector<std::pair<double,double>>& R) {
  CASE = cs; C0 = cs[0]; SWAP = cs.size() > 1 && cs[1] == '2' && C0 != 'K'; typedef std::pair<double,double> P2; P2 u(0, 1), t(0, .5), tw(OM0, .5), g8(0, .125), gm(.125, .5), gh(.5, GMAX), gs(0, 3.0/32), e(0, EM);
  if (cs == "K1") R = {P2(0, .5), u, P2(0, .25), u}; else if (cs == "K2") R = {gh, u, P2(0, .42), u};
  else if (cs == "M8" || cs == "MM") R = {cs == "M8" ? g8 : gm, t, P2(0, OM0), P2(0, 2), u}; else if (cs == "S0") R = {g8, tw, u, P2(0, 2), u};
  else if (C0 == 'A' || C0 == 'E') R = {g8, tw, u, P2(ET0, 1), P2(S0_, 1), u, u}; else if (C0 == 'B') R = {gm, tw, u, P2(ET0, 1), u, u, u};
  else if (C0 == 'C') R = {gm, tw, u, P2(0, ET0), P2(0, UL), u, u}; else if (C0 == 'H') R = {gh, t, u, P2(ETH, 1), u, u, u};
  else if (C0 == 'J') R = {gh, t, u, P2(0, ETH), P2(0, UH), u, u}; else if (cs == "S") R = {gs, t, e, P2(0, 2), P2(TH0, 1)};
  else if (C0 == 'R') R = {gs, t, e, P2(0, LM), P2(0, DD), u, u}; else if (C0 == 'P') R = {gs, t, e, P2(0, LM), P2(0, UU), u, u};
  else if (C0 == 'Q') R = {gs, t, e, u, P2(0, 1/UU), P2(0, DD), u}; else return false;
  DIM = R.size(); return true; }
#ifndef NOMAIN
int main(int ac, char** av) {
  std::vector<std::pair<double,double>> R; if (ac < 2 || !setup(av[1], R)) return 2;
  int nt = ac > 2 ? atoi(av[2]) : 4; MF = ac > 3 ? atof(av[3]) : 1.0; maxev = (long long)((ac > 4 ? atof(av[4]) : 1e6)*1e6);
  if (ac > 6) { double a = atof(av[5]), b = atof(av[6]); if (!(R[0].first <= a && a < b && b <= R[0].second)) return 3; R[0] = {a, b}; }
  Box B; B.dep = 0; for (int i = 0; i < DIM; i++) { B.l[i] = R[i].first; B.h[i] = R[i].second; W0[i] = B.h[i] - B.l[i]; }
  printf("case %s margin-factor %g box", av[1], MF); for (int i = 0; i < DIM; i++) printf(" [%.17g,%.17g]", B.l[i], B.h[i]); printf("\n"); fflush(stdout);
  auto t0 = std::chrono::steady_clock::now(); Res r = ev(B.l, B.h); nev++; B.ns = r.ns; B.xm = r.xm; if (r.code) { cnt[r.code]++; depc[0]++; } else pool.push_back(B);
  std::vector<std::thread> T; for (int i = 0; i < nt; i++) T.emplace_back(worker); for (auto& t : T) t.join();
  // exact volume check: sum over certified leaves of 2^-depth must be 1 (carry arithmetic on integers)
  std::vector<long long> d(depc, depc + 400); bool ok = true; int deepest = 0; for (int i = 399; i > 0; i--) { if (depc[i] && !deepest) deepest = i; if (d[i] & 1) ok = false; d[i-1] += d[i] >> 1; } bool full = ok && d[0] == 1;
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(); long long tot = 0; double vol = 0; for (int i = 0; i < 400; i++) vol += std::ldexp((double)depc[i], -i); for (int i = 1; i < 6; i++) tot += cnt[i];
  printf("  certified boxes %lld: no check needed %lld, NS %lld, X %lld, last test %lld, F<=0 %lld; evaluations %lld; deepest %d; volume adds up to 1: %s (%.6f); %.1fs, %d threads\n", tot, cnt[1], cnt[2], cnt[3], cnt[4], cnt[5], (long long)nev, deepest, full ? "yes" : "NO", vol, sec, nt);
  if (nopen) { printf("  OPEN %lld, hull", nopen); for (int i = 0; i < DIM; i++) printf(" [%.5g,%.5g]", openl[i], openh[i]); printf("\n"); }
  printf("VERDICT %s: %s\n", av[1], (nopen == 0 && full && !stop) ? "PROVED" : "NOT PROVED"); return !(nopen == 0 && full && !stop); }
#endif
