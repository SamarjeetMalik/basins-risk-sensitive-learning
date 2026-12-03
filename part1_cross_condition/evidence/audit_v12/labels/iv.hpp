// Interval arithmetic for the v12 audit, written from scratch.
// IEEE binary64, round to nearest, no FMA contraction (-ffp-contract=off).  Every result r of + - * / is moved outward by |r| 2^-52 + 1e-300,
// more than its rounding error (|r| 2^-53, or 2^-1075), and more than one ulp, so the move survives its own rounding.
// Domains are guarded by a thread-local flag BAD: log needs inputs in [1e-60,1e60], exp needs |argument| <= 300, division needs a positive lower end
// >= 1e-60.  When a guard fails, BAD is set and the whole evaluation is thrown away (the box is then only split).  So inf and NaN cannot be used.
// A final check also needs every certifying number to be finite.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include "tables.hpp"
inline thread_local bool BAD=false;
static inline double dn(double x){ return x-(std::fabs(x)*2.220446049250313e-16+1e-300); }
static inline double up(double x){ return x+(std::fabs(x)*2.220446049250313e-16+1e-300); }
struct I{ double lo,hi; I():lo(0),hi(0){} I(double a):lo(a),hi(a){} I(double a,double b):lo(a),hi(b){} };
static inline I operator+(I a,I b){ return I(dn(a.lo+b.lo),up(a.hi+b.hi)); }
static inline I operator-(I a,I b){ return I(dn(a.lo-b.hi),up(a.hi-b.lo)); }
static inline I operator-(I a){ return I(-a.hi,-a.lo); }
static inline I operator*(I a,I b){
  if(a.lo>=0&&b.lo>=0){ double l=dn(a.lo*b.lo); return I(l<0?0.0:l,up(a.hi*b.hi)); }
  double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
  return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s)))); }
static inline I rec(I b){ if(!(b.lo>=1e-60)){ BAD=true; return I(0,1);} return I(dn(1/b.hi),up(1/b.lo)); }
static inline I operator/(I a,I b){ if(!(b.lo>=1e-60)){ BAD=true; return I(0,1);}
  double p=a.lo/(a.lo>=0?b.hi:b.lo), q=a.hi/(a.hi>=0?b.lo:b.hi); double l=dn(p); if(a.lo>=0&&l<0)l=0; return I(l,up(q)); }
static inline I pos(I a){ return I(std::max(a.lo,0.0),std::max(a.hi,0.0)); }
static inline I clampI(I a,double l,double h){ return I(std::min(std::max(a.lo,l),h),std::min(std::max(a.hi,l),h)); }
static inline I meet(I a,I b){ I r(std::max(a.lo,b.lo),std::min(a.hi,b.hi)); if(!(r.lo<=r.hi)) return a; return r; }
// approximate ln(x) with |error| <= 1e-15 (1+|e|), 2^e the scale of x.
//  x = 2^e m exactly, m in [0.70,1.42]; c = i/128 nearest to m; m-c is exact (Sterbenz); |t| <= 0.0056; the series is cut after t^8 (remainder < 1e-21);
//  Horner error < 1e-17; table error < 6e-17; e*LN2_ error < 1.1e-16|e|; two additions < 2(0.7|e|+0.36)1.2e-16.  Total < 3e-16(1+|e|).  We use 1e-15(1+|e|).
static inline double ln_(double x,double&err){
  int e; double m=std::frexp(x,&e); m*=2; e-=1; if(m>1.4142){ m*=0.5; e+=1; }
  int i=(int)std::lround(m*128); if(i<90)i=90; if(i>182)i=182; double c=i/128.0, t=(m-c)/c;
  double s=t*(1-t*(0.5-t*(1.0/3-t*(0.25-t*(0.2-t*(1.0/6-t*(1.0/7-t*0.125)))))));
  err=1e-15*(1+std::abs(e)); return (e*LN2_+TLOG[i-90])+s; }
static inline I log(I a){ if(!(a.lo>=1e-60&&a.hi<=1e60)){ BAD=true; return I(0,1);} double e1,e2; double l=ln_(a.lo,e1); double h=l; e2=e1; if(a.hi!=a.lo) h=ln_(a.hi,e2);
  return I(dn(l-up(e1)),up(h+up(e2))); }
// approximate exp(y), |y| <= 300, relative error <= 1e-14.  k <= 27702 (15 bits), C1_ has at most 34 bits, so k C1_ is exact; y - k C1_ is exact or nearly so
//  (|result| < 0.0055+1e-9, error < 1e-18); k C2_ error < 1e-24; |r| < 0.0055; Taylor to r^6 (remainder < 1e-19); rounding < 8e-16 in all.  We use 1e-14.
static inline double ex_(double y){ double k=std::nearbyint(y*92.33248261893648); double r=(y-k*C1_)-k*C2_;
  double p=1+r*(1+r*(0.5+r*(1.0/6+r*(1.0/24+r*(1.0/120+r*(1.0/720)))))); long K=(long)k; long j=((K%64)+64)%64, n=(K-j)/64; return std::ldexp(p*TEXP[j],(int)n); }
static inline I exp(I a){ if(!(a.lo>=-300&&a.hi<=300)){ BAD=true; return I(0,1);} double l=ex_(a.lo), h=(a.hi==a.lo)?l:ex_(a.hi); return I(l*(1-1e-14),h*(1+1e-14)); }
static inline I pw(I x,I p){ return exp(p*log(x)); }
