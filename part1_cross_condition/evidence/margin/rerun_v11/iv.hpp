// Own interval arithmetic for audit_v11 (no code shared with the authors or with earlier audits).
// Assumes IEEE-754 binary64, round to nearest, no contraction (-ffp-contract=off -fno-fast-math).
// Outward rounding: x -> x -/+ (|x| 2^-52 + 1e-300).  |x| 2^-52 is at least one ulp of x, so this is at least one ulp outward.
// Infinities/NaN: a lower bound that is NaN or < -1e290 becomes -inf, one above 1e290 becomes 1e290 (a weaker bound); upper bounds are the mirror image.
#pragma once
#include <cmath>
#include <algorithm>
#include <limits>
static const double INF = std::numeric_limits<double>::infinity();
static const double EPS = 0x1p-52, TINY = 1e-300, BIG = 1e290;
static inline double dn(double x) { if (!(x >= -BIG)) return -INF; if (x > BIG) return BIG; return x - (std::fabs(x)*EPS + TINY); }
static inline double up(double x) { if (!(x <= BIG)) return INF; if (x < -BIG) return -BIG; return x + (std::fabs(x)*EPS + TINY); }
static inline double ml(double a, double b) { return (a == 0 || b == 0) ? 0.0 : a*b; }          // 0 * inf = 0 for interval endpoints
struct I { double l, h; I() : l(0), h(0) {} I(double a) : l(a), h(a) {} I(double a, double b) : l(a), h(b) {} };
static inline I operator+(I a, I b) { return I(dn(a.l + b.l), up(a.h + b.h)); }
static inline I operator-(I a) { return I(-a.h, -a.l); }
static inline I operator-(I a, I b) { return I(dn(a.l - b.h), up(a.h - b.l)); }
static inline I operator*(I a, I b) {
  double p = ml(a.l, b.l), q = ml(a.l, b.h), r = ml(a.h, b.l), t = ml(a.h, b.h);
  return I(dn(std::min(std::min(p, q), std::min(r, t))), up(std::max(std::max(p, q), std::max(r, t)))); }
static inline I rec(I b) { if (!(b.l > 0)) return I(-INF, INF); return I(b.h == INF ? 0.0 : std::max(dn(1/b.h), 0.0), up(1/b.l)); }
static inline I operator/(I a, I b) { return a*rec(b); }
static inline I sq(I a) { double m = std::max(std::fabs(a.l), std::fabs(a.h)), n = (a.l <= 0 && a.h >= 0) ? 0 : std::min(std::fabs(a.l), std::fabs(a.h));
  return I(std::max(dn(ml(n, n)), 0.0), up(ml(m, m))); }
static inline I meet(I a, I b) { return I(std::max(a.l, b.l), std::min(a.h, b.h)); }             // both contain the true value
static inline I at0(I a) { return I(std::max(a.l, 0.0), std::max(a.h, 0.0)); }                   // for quantities known to be >= 0
static inline I cl(I a, double lo, double hi) { return I(std::min(std::max(a.l, lo), hi), std::min(std::max(a.h, lo), hi)); } // known to be in [lo, hi]
// ln 2 = L1 + L2, L1 has 33 significant bits (so k*L1 is exact for |k| < 2^20), L2 in [L2l, L2h]; checked by test_iv.py
static const double L1 = 0x1.62e42fefp-1, L2l = 0x1.473de6af278ecp-34, L2h = 0x1.473de6af278eep-34;
// bound of exp(x) at a number x
static inline double ex(double x, bool U) {
  if (std::isnan(x)) return U ? INF : 0.0;
  if (x < -690) return U ? 1e-299 : 0.0;
  if (x > 660) return U ? INF : 1e286;
  double k = std::floor(x/0.6931471805599453);
  double t = x - k*L1;                                            // rounded; enclosed next
  double b = U ? (k >= 0 ? ml(k, L2l) : ml(k, L2h)) : (k >= 0 ? ml(k, L2h) : ml(k, L2l));
  double r = U ? up(up(t) - dn(b)) : dn(dn(t) - up(b));           // bound of x - k ln 2, which is in about [0, 0.6932]
  if (r < 0) { if (!U) { k -= 1; r = dn(dn(dn(x - k*L1)) - up(k >= 0 ? k*L2h : k*L2l)); } else r = 0; }
  if (!(r <= 0.75) || r < 0) return U ? INF : 0.0;
  double p = 1;
  if (U) { for (int n = 18; n >= 1; n--) p = up(1 + up(up(r*p)/n)); p = up(p + 1e-18); }          // 0.75^19/19! e^0.75 < 1e-18
  else for (int n = 18; n >= 1; n--) p = dn(1 + dn(dn(r*p)/n));
  return std::ldexp(p, (int)k); }
// bound of log(x) at a number x > 0: guess y0 (any double), then log x = y0 + log(1+t), t = x exp(-y0) - 1, and t - t^2 <= log(1+t) <= t for |t| < 1/2
static inline double lg(double x, bool U) {
  if (std::isnan(x)) return U ? INF : -INF;
  if (!(x > 1e-290)) return U ? -667.0 : -INF;                    // ln 1e-290 = -667.7
  if (x > 1e285) return U ? INF : 656.0;                          // ln 1e285 = 656.2
  double y0 = std::log(x);
  if (U) { double t = up(up(x*ex(-y0, true)) - 1); if (!(std::fabs(t) < 0.01)) return INF; return up(y0 + t); }
  double t = dn(dn(x*ex(-y0, false)) - 1); if (!(std::fabs(t) < 0.01)) return -INF; return dn(y0 + dn(t - up(t*t))); }
static inline I lnI(I x) { return I(x.l > 0 ? lg(x.l, false) : -INF, lg(x.h, true)); }           // x known to be >= 0
static inline I exI(I x) { return I(ex(x.l, false), ex(x.h, true)); }
static inline I pw(I x, I e) { return exI(e*lnI(x)); }                                            // x >= 0 (value taken only where x > 0)
