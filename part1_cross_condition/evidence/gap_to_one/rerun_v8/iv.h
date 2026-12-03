// Own float64 interval arithmetic: every +,-,*,/ is moved outward by one ulp (nextafter done on the bits).
// exp/log: own series evaluated in this interval arithmetic with explicit remainders.  NaN endpoint -> +-inf (whole line).
#pragma once
#include <cmath>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <limits>
static const double INF = std::numeric_limits<double>::infinity();
static inline double up(double x){ if(!(x<INF)) return INF; if(x==-INF) return -std::numeric_limits<double>::max(); if(x==0) return 4.9e-324;
  int64_t b; std::memcpy(&b,&x,8); b += (x>0)?1:-1; std::memcpy(&x,&b,8); return x; }
static inline double dn(double x){ return -up(-x); }
struct I { double lo,hi; I():lo(0),hi(0){} I(double a):lo(a),hi(a){} I(double a,double b):lo(a),hi(b){ if(lo!=lo) lo=-INF; if(hi!=hi) hi=INF; } };
static inline I operator+(const I&a,const I&b){ double l=a.lo+b.lo,h=a.hi+b.hi; return I(l!=l?-INF:dn(l), h!=h?INF:up(h)); }
static inline I operator-(const I&a){ return I(-a.hi,-a.lo); }
static inline I operator-(const I&a,const I&b){ return a+(-b); }
static inline double mulz(double a,double b){ if(a==0||b==0) return 0; return a*b; }       // 0*inf = 0 (limits of finite values)
static inline I operator*(const I&a,const I&b){ double p=mulz(a.lo,b.lo),q=mulz(a.lo,b.hi),r=mulz(a.hi,b.lo),s=mulz(a.hi,b.hi);
  double l=std::min(std::min(p,q),std::min(r,s)), h=std::max(std::max(p,q),std::max(r,s)); if(p!=p||q!=q||r!=r||s!=s) return I(-INF,INF); return I(dn(l),up(h)); }
static inline I inv(const I&b){ if(!(b.lo>0)&&!(b.hi<0)) return I(-INF,INF); return I(dn(1/b.hi),up(1/b.lo)); }   // same sign
static inline I operator/(const I&a,const I&b){ if(!(b.lo>0)&&!(b.hi<0)) return I(-INF,INF); return a*inv(b); }
static inline I meet(const I&a,const I&b){ return I(std::max(a.lo,b.lo),std::min(a.hi,b.hi)); }
static inline I hull(const I&a,const I&b){ return I(std::min(a.lo,b.lo),std::max(a.hi,b.hi)); }
static inline I sqr(const I&a){ double m=std::max(std::fabs(a.lo),std::fabs(a.hi)); double n=(a.lo<=0&&a.hi>=0)?0:std::min(std::fabs(a.lo),std::fabs(a.hi)); return I(std::max(0.0,dn(n*n)),up(m*m)); }
static const I LN2(0.6931471805599452862,up(0.6931471805599452862));
static inline I logp(double x){           // x > 0 finite
  if(!(x>0)) return I(-INF,-INF+0); if(x==INF) return I(709,INF); if(x<1e-300) return I(-INF,-690);
  int e; double m=std::frexp(x,&e); if(m<0.70710678118654752){ m*=2; e--; }
  I t=(I(m)-I(1))/(I(m)+I(1)); I t2=sqr(t); I s(0,0); const int N=13;
  for(int j=N;j>=0;j--) s=s*t2+I(1)/I(2*j+1);
  s=s+I(0,1e-20);                          // remainder <= t2^14/(29(1-t2)) < 1e-22, t2 < 0.0295
  return I(2)*t*s+I(e)*LN2; }
static inline I expp(double x){
  if(x!=x) return I(0,INF); if(x>600) return I(1e260,INF); if(x<-600) return I(0,1e-260);
  double k=std::nearbyint(x/0.6931471805599453); I r=I(x)-I(k)*LN2; I s(1); const int N=18;      // |r| <= 0.35
  for(int n=N;n>=1;n--) s=I(1)+s*r/I(n);
  s=s+I(-1e-20,1e-20);                     // remainder < 0.36^19/19! e^.36 < 1e-25
  return I(dn(std::ldexp(s.lo,(int)k)),up(std::ldexp(s.hi,(int)k))); }
static inline I log(const I&a){ I l=logp(a.lo),h=logp(a.hi); double lo=(a.lo>0)?l.lo:-INF, hi=(a.hi>0)?h.hi:INF; return I(lo,hi); } // hi<=0: whole line
static inline I exp(const I&a){ return I(expp(a.lo).lo,expp(a.hi).hi); }
static inline I pos(const I&a){ return I(std::max(a.lo,0.0),std::max(a.hi,0.0)); }
