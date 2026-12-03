// Evaluator for audit_v11's own proof.  See prove.cpp for what is proved and how it is used.
// FORMULAS (derived from J; checked by ../hand/identities.py).  k = 1-gamma, p = (1-s)/s:
//   R_tau(s) rho^gamma = f(p) (no power of s), so R_tau'(s) has the sign of -f'(p) = -s^(2k) T, with A_j = rho s^2 + j eta s dl + dl^2, dl = 1-s, and
//   T = tau (D1 A1'^(-1-k) + D3 A3'^(-1-k)) + (1-2tau) D2 A2'^(-1-k), where the D's are quadratic forms in (s, dl).
//   T < 0 (strict) means R_tau'(s) > 0, so s is not a saddle.
//   X/(S gamma) = gamma F_R s^(2k-1) (xy)^(-k) + sum_j w_j (k v_j + gamma c_j Q_j) Q_j^(-1-k).
// Scale: eta = N h, rho = N^2 r, dl = N d, 1-x = N a, 1-y = N b.  T = N^(-2k) T^, X/(S gamma) = N^(-2k) X^, F_R = N^(1-2k) F^.
#pragma once
#include "iv.hpp"
struct Par { I g, k, tau, N, h, r, eta, rho, s, d; };
//   E_R = dF_R/ds = N^(-2k) E^, with m1 = (eta-rho)s + (1-eta)dl, m3 = dl - rho s, V = dl + (eta-rho)s (all in units of N) and
//   E^ = tau([2k m1^2/A1 - c1] A1^-k + [2k m3^2/A3 - c3] A3^-k) + (1-2tau)[k V(2V-h)/A2 - c2] A2^-k;   T = (1-2k) F_R - s E_R.
//   So for gamma <= 1/2 (2k >= 1), E_R > 0 and F_R > 0 give T < 0.  All statements assume F_R > 0.
struct Dia { double Tu, Fl, Fu, El; };                                // upper bound of T^, bounds of F^, lower bound of E^ (-inf unless gamma <= 1/2)
// bounds of tau*a + (1-2tau)*b, affine in tau for fixed a, b and increasing in both
static inline double mixlo(I t, double a, double b) { double z = INF;
  for (double v : {t.l, t.h}) z = std::min(z, dn((I(v)*I(a)).l + (at0(I(1) - I(2)*I(v))*I(b)).l)); return z; }
static inline double mixup(I t, double a, double b) { return -mixlo(t, -a, -b); }
static inline Dia dia(const Par& p) {
  const I &k = p.k, &s = p.s, &d = p.d, &h = p.h, &r = p.r;
  I s2 = sq(s), d2 = sq(d), sd = s*d, Nr = p.N*r, w = h - Nr, e1 = I(1) - p.eta, P = I(1) - I(2)*k;        // P = 1-2k
  I A3 = r*s2 + d2, A2 = A3 + h*sd, A1 = A2 + h*sd;
  I p3 = pw(A3, -k), p2 = pw(A2, -k), p1 = pw(A1, -k);
  I hw = h*w;
  I D3 = P*d2 + I(2)*(k*(Nr*sd)) + r*s2;
  I D2 = P*d2 + (h*(I(1) - I(3)*k) + I(2)*(k*Nr))*sd + (r - k*hw)*s2;
  I D1 = (e1*P)*d2 + I(2)*((h*(e1*p.g) - k*w)*sd) + (e1*r - I(2)*(k*hw))*s2;
  I V = d + w*s;
  // D_j/A_j, two ways (the second way uses s + dl = 1: D3 = P A3 + 2k r s, D1 = (1-eta) P A1 + 2k s (r - h^2), D2 = (gamma - k N V) A2 - k s (V^2 - r))
  I q3 = meet(D3*rec(A3), P + I(2)*(k*((r*s)*rec(A3))));
  I q2 = meet(D2*rec(A2), (p.g - k*(p.N*V)) - (k*s)*((sq(V) - r)*rec(A2)));
  I q1 = meet(D1*rec(A1), e1*P + I(2)*((k*s)*((r - sq(h))*rec(A1))));
  I t3 = p3*q3, t2 = p2*q2, t1 = p1*q1;
  I m1 = at0(w*s + e1*d), m3 = d - Nr*s;                                     // m1 not known >= 0 when rho > eta, see below
  if (!(w.l >= 0)) m1 = w*s + e1*d;
  I f1 = m1*p1 + m3*p3, f2 = V*p2;
  Dia o; o.Tu = mixup(p.tau, up(t1.h + t3.h), t2.h); o.Fl = mixlo(p.tau, f1.l, f2.l); o.Fu = mixup(p.tau, f1.h, f2.h); o.El = -INF;
  if (p.g.h <= 0.5) { I R3 = meet(at0(sq(m3)*rec(A3)), I(0.0, INF)), c2 = e1 + p.rho;
    I g3 = p3*(I(2)*(k*R3) - (I(1) + p.rho)), g1 = p1*(I(2)*(k*(sq(m1)*rec(A1))) - (c2 - p.eta)), g2 = p2*(k*((V*(I(2)*V - h))*rec(A2)) - c2);
    o.El = mixlo(p.tau, dn(g1.l + g3.l), g2.l); }
  return o; }
// lower bound of (A/q + B) q^-k over q in [q.l, q.h] (q > 0), for numbers A, B.  For fixed k:  A, B >= 0: decreasing;  A < 0 <= B: increasing, then
// decreasing (minimum at an end);  A, B < 0: increasing.
static inline double at(double q, double A, double B, I k) { double n = dn((I(A)/I(q)).l + B); I z = pw(I(q), -k); return n >= 0 ? dn(ml(n, z.l)) : dn(ml(n, z.h)); }
static inline double qt(I q, double A, double B, I k) {
  double H = std::max(q.h, 1e-280);                                          // q <= H
  if (A >= 0 && B >= 0) return at(H, A, B, k);
  if (A < 0) { if (!(q.l > 1e-280)) return -INF; double v = at(q.l, A, B, k); return B >= 0 ? std::min(v, at(H, A, B, k)) : v; }
  if (!(q.l > 1e-280)) return -INF;                                          // A >= 0 > B: not attained by valid points, separate bound
  return dn(dn(ml(dn(A/H), pw(I(H), -k).l)) + dn(ml(B, pw(I(q.l), -k).h))); }
struct Qs { I q1, q2, q3; };
static inline Qs qs(const Par& p, I x, I y, I a, I b) { Qs o; I xy = x*y, ab = a*b;
  o.q3 = at0(p.r*xy + ab); o.q2 = at0(o.q3 + p.h*(a*y));
  o.q1 = at0(meet(o.q2 + p.h*(b*x), p.r*xy + p.h*(a + b) + (I(1) - I(2)*p.eta)*ab)); return o; }
// lower bound of X^ - C term
static inline double xlo(const Par& p, const Qs& q) {
  I e1 = I(1) - p.eta; double kr = std::max((p.k*p.r).l, 0.0);
  double g1 = (p.g*(e1 + p.rho - p.eta)).l, g2 = std::max((p.g*(e1 + p.rho)).l, 0.0), g3 = std::max((p.g*(I(1) + p.rho)).l, 0.0);
  double f1 = qt(q.q1, (p.k*(p.r - sq(p.h))).l, g1, p.k), f2 = qt(q.q2, kr, g2, p.k), f3 = qt(q.q3, kr, g3, p.k);
  return mixlo(p.tau, dn(f1 + f3), f2); }
