// Re-proves the label of every saved box with audit_v11's own formulas (eval.hpp).  Reads boxes on stdin: int64 n, int64 D, lo[n][D], hi[n][D] (float64), code[n] (int8).
// Usage: relabel KIND CASE THREADS        KIND = hi, lo or co
// Labels: 2 = NS (T < 0, or E_R > 0 when gamma <= 1/2; valid points have F_R > 0, so a piece with F_R <= 0 also passes: counted), 4 = X/(S gamma) > margin,
// 6 = X/(S gamma) > kappa/4 by the cooperative bound (here only that bound is tried), 5 = the box has no valid point.
// A box is cut (in its own coordinates) until every piece passes or has no valid point.  The charts are those of the paper; nothing else is.
// omega < tau is used only in the cases of Prop marginreg other than N1 and N5 (so N1 and N5 are re-proved in the form the strip needs).
#include "eval.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <thread>
#include <atomic>
#include <cstring>
static std::string KIND, CS; static int D;
struct Out { bool empty; double ns, xm, coop, Fu; };
static double npow(double Nh, I k) { return std::min(ex((I(2)*I(std::max(k.l, 0.0))*lnI(I(std::min(std::max(Nh, 1e-280), 1.0)))).h, true), 1.0); }
static Out ev(const double* L, const double* H, int code) {
  I z[7]; for (int i = 0; i < D; i++) z[i] = I(L[i], H[i]);
  Out o{false, -INF, -INF, -INF, INF}; Par p; p.g = z[0]; p.k = cl(I(1) - p.g, 0, 1); const I& k = p.k; bool hi = KIND == "hi", co = KIND == "co"; const char c0 = CS[0], c1 = CS[1];
  bool swap = c1 == '2';
  if (CS == "K" || CS == "N1") {                                       // (gamma, eta, b, h): u = b h, om s^2 = b^2 (1-h^2).  With b' = b/s: om + v^2 = b'^2, v = b' h
    I eta = z[1], b0 = z[2], f = z[3], u = b0*f, s = cl(I(1) - eta*u, 0.5, 1), b = b0/s, v = b*f, c = at0(I(1) - sq(f)), om = sq(b)*c;
    if (hi) { double k4 = up(k.h/4); if (om.l > k4 || u.l > k4) { o.empty = true; return o; } om.h = std::min(om.h, k4); u.h = std::min(u.h, k4); v = meet(v, u/s); }
    else { if (om.l > 0.1) { o.empty = true; return o; } }
    I e1 = at0(I(1) - eta), M = I(1) - eta*om, a1 = b*(b + I(2)*f), a2 = b*(b + f), br = c + I(2)*(k*((eta*v)*c)) + (I(1) - I(2)*k)*sq(f);
    I bg = b.l > 0 && b.h <= 1 ? pw(b, p.g) : I(0.0, b.h <= 1 ? std::max(ex((p.g*lnI(I(std::max(b.h, 1e-280)))).h, true), 0.0) : b.h);
    I c13 = I(2)*(k*((M + e1*v)*(I(1) + v))) - e1*a1 - bg*pw(b + I(2)*f, I(1) + k)*br, c2 = k*((v + M)*(I(2)*v + I(1))) - a2;
    o.ns = std::min(c13.l, c2.l); return o; }
  p.tau = z[1]; I x, y, a, b; double cf = 0; bool points = false; I m = hi ? I(0.25)*k : I(1.0/32);
  if (co && c0 != 'T') {
    I e = z[2], l; p.h = e; p.r = I(1); I te = p.tau*sq(e);
    if (CS == "S2") { I d = z[3], v = z[4]; l = d*v; p.N = d; p.d = I(1); p.h = e*v; p.r = sq(v); p.s = cl(I(1) - d, 0, 1); }
    else if (c0 == 'Q') { l = z[4]*z[3]; p.d = z[5]; } else { l = z[3]; p.d = z[4]; }
    I el = e*l; if (te.l > 1 || el.l > 1 || l.l > 0.74 || (sq(l)*at0(I(1) - te)).l > 0.0345) { o.empty = true; return o; }
    if (CS != "S2") { I dl = l*p.d; if (dl.l > 1) { o.empty = true; return o; } p.N = cl(l, 0, 0.74); p.s = cl(I(1) - dl, 0, 1); }
    p.eta = cl(el, 0, 1); p.rho = cl(sq(l), 0, 1);
    if (c0 == 'R') { I zz = p.d; a = cl(zz + at0(I(1.3) - zz)*z[5], 0, 1.3); b = cl(zz + at0(I(1.3) - zz)*z[6], 0, 1.3); points = true; }
    if (c0 == 'P') { a = cl(p.d + at0(I(4) - p.d)*z[5], 0, 4); b = p.d*z[6]; if ((p.N*a).l > 1) { o.empty = true; return o; } if (swap) std::swap(a, b); points = true; }
    if (points) { x = cl(I(1) - p.N*a, 0, 1); y = cl(I(1) - p.N*b, 0, 1); }
  } else {
    I om, eta, dl;
    if (CS == "N5") { om = z[2]; I dd = z[3], v = z[4]; eta = dd*v; if (eta.l > 0.08) { o.empty = true; return o; } p.N = dd; p.d = I(1); p.h = v; p.r = om*sq(v); p.eta = cl(eta, 0, 0.08); p.s = cl(I(1) - dd, 0, 1); }
    else { eta = z[2]; om = z[3]; p.eta = eta; bool units = CS == "N3" || CS == "N4" || CS == "T2" || c0 == 'C';
      if (!co) { if (om.l > p.tau.h) { o.empty = true; return o; } }
      if (units) { I u = z[4]; p.N = eta; p.h = I(1); p.r = om; p.d = u; dl = eta*u; if (dl.l > 1) { o.empty = true; return o; } p.s = cl(I(1) - dl, 0, 1);
        if ((CS == "N3" || CS == "T2") && (om*sq(p.s) + sq(u)).h < 0.0625) { o.empty = true; return o; }
        if (hi && om.h <= dn(k.l/4) && u.h <= dn(k.l/4)) { o.empty = true; return o; } }
      else { p.N = eta; p.h = I(1); p.r = om; p.s = z[4]; I u = cl(I(1) - z[4], 0, 1)/eta; p.d = u;
        if ((CS == "N2" || CS == "T1") && (om*sq(p.s) + sq(u)).h < 0.0625) { o.empty = true; return o; }
        if (hi && om.h <= dn(k.l/4) && u.h <= dn(k.l/4)) { o.empty = true; return o; } } }
    p.rho = cl(sq(p.eta)*om, 0, 1);
    const I& s = p.s; I dd = cl(I(1) - s, 0, 1);
    if (c0 == 'A' || c0 == 'B') { points = true; 
      if (CS == "A3") { I S(0.43), L_ = at0(s - S); x = cl(s - L_*z[5], 0, 1); y = cl(s - L_*z[6], 0, 1); a = cl(dd + L_*z[5], 0, 1)/eta; b = cl(dd + L_*z[6], 0, 1)/eta; swap = false;
        double sp = std::min(std::max(s.l, 1e-280), 1.0); cf = std::max(dn(ml(std::max(pw(I(sp), at0(I(2)*k - I(1))).l, 0.0), std::max(pw(I(std::min(std::max((x*y).h, 1e-280), 1.0)), -k).l, 0.0))), 0.0); }
      else { I low = cl(s*z[5], 0, 1), ilow = cl(dd + s*at0(I(1) - z[5]), 0, 1), ihigh = c0 == 'A' ? cl(dd*at0(I(1) - z[6]), 0, 1) : cl(I(1) - z[6], 0, 1), high = c0 == 'A' ? cl(I(1) - ihigh, 0, 1) : z[6];
        double sp = std::min(std::max(s.h, 1e-280), 1.0), wp = std::min(std::max((z[5]*high).h, 1e-280), 1.0);
        cf = std::max(dn(ml(std::max(pw(I(sp), -p.g).l, 0.0), std::max(pw(I(wp), -k).l, 0.0))), 0.0); x = low; y = high; a = ilow/eta; b = ihigh/eta; if (swap) { std::swap(x, y); std::swap(a, b); } } }
    if (c0 == 'C') { points = true; double U = hi ? 1.0 : 6.4; const I& u = p.d; b = cl(u + at0(I(U) - u)*z[5], 0, U); a = cl(I(U)*z[6], 0, U); if ((eta*a).l > 1 || (eta*b).l > 1) { o.empty = true; return o; } if (swap) std::swap(a, b);
      x = cl(I(1) - eta*a, 0, 1); y = cl(I(1) - eta*b, 0, 1); cf = 1; }   // valid points have min(x,y) <= s
  }
  if (code == 5) return o;
  if (code == 2 || points) { Dia q = dia(p); o.ns = std::max(-q.Tu, q.El); o.Fu = q.Fu;
    if (points && code != 2) { double ct = (co || !(q.Fl > 0)) ? 0.0 : std::max(dn(ml(dn(ml(dn(ml(p.g.l, p.N.l)), q.Fl)), cf)), 0.0);
      Qs w = qs(p, x, y, a, b); o.xm = dn(dn(xlo(p, w) + ct) - up(m.h*npow(p.N.h, k)));
      o.coop = (p.g*(I(1) - p.eta + p.rho) - m + (k*(p.r - p.tau*sq(p.h)))*rec(w.q1)).l; } }
  if (c0 == 'Q' && code == 4) {
    I aa = z[3], rr = z[4], zc = p.d*z[6], e = z[2], xl = cl(I(1) - aa, 0, 1), oo = cl(I(1) - p.N*zc, 0, 1), q3 = at0(rr*(xl*oo) + zc), big = e*oo, sm = e*(rr*(zc*xl)), q2 = q3 + (swap ? sm : big), q1 = q2 + (swap ? big : sm);
    I e1 = I(1) - p.eta, m1 = -(I(1) + k), m0 = -k;
    auto one = [&](I q, double A, I E) -> double { double Hq = std::max(q.h, 1e-280); if (A >= 0) return dn(ml(A, pw(I(Hq), E).l)); if (!(q.l > 1e-280)) return -INF; return dn(ml(A, pw(I(q.l), E).h)); };
    double T1 = mixlo(p.tau, dn(one(q1, (k*(I(1) - sq(e))).l, m1) + one(q3, k.l, m1)), one(q2, k.l, m1)), T2 = mixlo(p.tau, dn(one(q1, (e1 + p.rho - p.eta).l, m0) + one(q3, 1.0, m0)), one(q2, std::max((e1 + p.rho).l, 0.0), m0));
    if (T1 > 0 && T2 > 0) { I t = p.g*lnI(I(T2)) + k*(lnI(I(T1)) - I(2)*lnI(I(std::max(aa.h, 1e-280)))); o.xm = dn(ex(t.l, false) - m.h); } else o.xm = std::min(std::min(std::max(T1, -1e200), std::max(T2, -1e200)), 0.0) - 1; }
  return o; }
static long long N_; static std::vector<double> lo_, hi_; static std::vector<int8_t> cd_;
static std::atomic<long long> nxt(0), direct(0), cut(0), failed(0), pieces(0), byF(0); static std::atomic<int> maxd(0);
struct B7 { double l[7], h[7]; int dep; };
static int judge(const Out& o, int code) { if (o.empty) return 1; if (code == 5) return 0; if (o.Fu <= 0 && code != 5) return 2; if (code == 2) return o.ns > 0; if (code == 4) return o.xm > 0; if (code == 6) return o.coop > 0; return 0; }
static double score(const Out& o, int code) { return code == 2 ? o.ns : code == 4 ? o.xm : code == 6 ? o.coop : -INF; }
static void work() { double W[7];
  for (;;) { long long i0 = nxt.fetch_add(512); if (i0 >= N_) return;
    for (long long i = i0; i < std::min(N_, i0 + 512); i++) { int code = cd_[i]; B7 b; memcpy(b.l, &lo_[i*D], 8*D); memcpy(b.h, &hi_[i*D], 8*D); b.dep = 0;
      for (int j = 0; j < D; j++) W[j] = std::max(b.h[j] - b.l[j], 1e-300);
      int r = judge(ev(b.l, b.h, code), code); if (r) { direct++; if (r == 2) byF++; continue; }
      std::vector<B7> st{b}; long long np = 0; bool ok = true;
      while (!st.empty()) { B7 c = st.back(); st.pop_back(); np++;
        if (c.dep > 60 || np > 200000) { ok = false; break; }
        Out o0 = ev(c.l, c.h, code); int bj = -1; double bv = -INF; int b1 = 0, b2 = 0; double wm = 0; int wj = 0; for (int j = 0; j < D; j++) { double w = (c.h[j] - c.l[j])/W[j]; if (w > wm) { wm = w; wj = j; } }
        for (int j = 0; j < D; j++) { if (c.dep % 6 == 5 && j != wj) continue; double md = 0.5*(c.l[j] + c.h[j]); if (!(md > c.l[j] && md < c.h[j])) continue; B7 p1 = c, p2 = c; p1.h[j] = md; p2.l[j] = md; Out q1 = ev(p1.l, p1.h, code), q2 = ev(p2.l, p2.h, code);
          int r1 = judge(q1, code), r2 = judge(q2, code); double v1 = r1 ? 0 : std::min(score(q1, code), 0.0), v2 = r2 ? 0 : std::min(score(q2, code), 0.0); v1 = std::max(v1, -1e100); v2 = std::max(v2, -1e100);
          double den = std::max(-std::max(score(o0, code), -1e100), 1e-300), v = (v1 + v2)/den + 1e-6*(c.h[j] - c.l[j])/W[j]/wm + 0.3*((r1 > 0) + (r2 > 0)); if (v > bv) { bv = v; bj = j; b1 = r1; b2 = r2; } }
        if (bj < 0) { ok = false; break; }
        double md = 0.5*(c.l[bj] + c.h[bj]); c.dep++; int dd = maxd; while (c.dep > dd && !maxd.compare_exchange_weak(dd, c.dep)) {}
        if (!b1) { B7 q = c; q.h[bj] = md; st.push_back(q); } if (!b2) { B7 q = c; q.l[bj] = md; st.push_back(q); } if (b1 == 2 || b2 == 2) byF++; }
      pieces += np; if (ok) cut++; else { failed++; printf("FAILED code %d lo", code); for (int j = 0; j < D; j++) printf(" %a", lo_[i*D + j]); printf(" hi"); for (int j = 0; j < D; j++) printf(" %a", hi_[i*D + j]); printf("\n"); } } } }
int main(int ac, char** av) { KIND = av[1]; CS = av[2]; int nt = atoi(av[3]); int64_t n, d; if (fread(&n, 8, 1, stdin) != 1 || fread(&d, 8, 1, stdin) != 1) return 2; N_ = n; D = d; lo_.resize(n*d); hi_.resize(n*d); cd_.resize(n);
  if (fread(lo_.data(), 8, n*d, stdin) != (size_t)(n*d) || fread(hi_.data(), 8, n*d, stdin) != (size_t)(n*d) || fread(cd_.data(), 1, n, stdin) != (size_t)n) return 2;
  std::vector<std::thread> T; for (int i = 0; i < nt; i++) T.emplace_back(work); for (auto& t : T) t.join();
  printf("%lld boxes: direct %lld, after cutting %lld (%lld cuts, deepest %d), used F_R<=0 in %lld, FAILED %lld\n", (long long)N_, (long long)direct, (long long)cut, (long long)pieces, (int)maxd, (long long)byF, (long long)failed); return failed > 0; }
