// Model functions for the v12 audit (general units: rho = lam^2 R, eta = lam E, 1-s = lam u, 1-x = lam al, 1-y = lam be).
// Everything is affine in tau: H = tau*Ha + (1-2tau)*Hb.
//  F = lam^(2k-1) F_R, G = lam^(2k) G_R, X0 = lam^(2k) X/(S gamma) without its C term, C term = gamma lam K F with K = s^(1-2gamma) (xy)^(-k).
//  G_b is written with V (E s + 2u), from Q2' (not the paper's V^2 form).
#pragma once
#include "iv.hpp"
static const int NV=6;
struct G6{ I v; I d[NV]; G6(){} G6(double a):v(a){} G6(I a):v(a){} };
static inline G6 operator+(const G6&a,const G6&b){ G6 r; r.v=a.v+b.v; for(int i=0;i<NV;i++) r.d[i]=a.d[i]+b.d[i]; return r; }
static inline G6 operator-(const G6&a,const G6&b){ G6 r; r.v=a.v-b.v; for(int i=0;i<NV;i++) r.d[i]=a.d[i]-b.d[i]; return r; }
static inline G6 operator*(const G6&a,const G6&b){ G6 r; r.v=a.v*b.v; for(int i=0;i<NV;i++) r.d[i]=a.v*b.d[i]+b.v*a.d[i]; return r; }
static inline G6 operator*(double c,const G6&b){ G6 r; I C(c); r.v=C*b.v; for(int i=0;i<NV;i++) r.d[i]=C*b.d[i]; return r; }
static inline G6 operator+(double c,const G6&b){ G6 r=b; r.v=I(c)+b.v; return r; }
static inline G6 operator-(double c,const G6&b){ G6 r; r.v=I(c)-b.v; for(int i=0;i<NV;i++) r.d[i]=-b.d[i]; return r; }
static inline G6 operator-(const G6&b,double c){ G6 r=b; r.v=b.v-I(c); return r; }
static inline G6 operator/(const G6&a,const G6&b){ G6 r; I q=rec(b.v); r.v=a.v/b.v; for(int i=0;i<NV;i++) r.d[i]=(a.d[i]-r.v*b.d[i])*q; return r; }
static inline G6 pw(const G6&x,const G6&p){ G6 r; I L=log(x.v); I y=exp(p.v*L); I t=p.v/x.v; if(p.v.hi<=0){ I m=(-p.v)/x.v; t=-m; } r.v=y; for(int i=0;i<NV;i++) r.d[i]=y*(t*x.d[i]+L*p.d[i]); return r; }
static inline I operator*(double c,I b){ return I(c)*b; } static inline I operator+(double c,I b){ return I(c)+b; } static inline I operator-(double c,I b){ return I(c)-b; } static inline I operator-(I b,double c){ return b-I(c); }
static inline I& val(I&a){ return a; } static inline const I& val(const I&a){ return a; } static inline I& val(G6&a){ return a.v; } static inline const I& val(const G6&a){ return a.v; }
template<class T> struct Out{ T Fa,Fb,Ga,Gb,Ja,Jb,Xa,Xb,Ca,Cb; };   // Ca, Cb: the C term gamma lam K F
// Which terms are replaced by constants (their lower bound on the whole box).  With coefficients a, b >= 0, a Z^(-1-k) + b Z^(-k) decreases in Z.
struct Plan{ bool c1=false,c2=false,c3=false,cK=false; double v1=0,v2=0,v3=0,vK=0; };
static inline double decLow(I Z,I a,I b,I g){ I h(Z.hi>1e-50?Z.hi:1e-50); I k=1.0-g; I y=pw(h,-k); return (I(a.lo)*(y/h)+I(b.lo)*y).lo; }
enum Mode{ NAT, ADM, PT };   // natural bound on a box (lower ends of X0 only); derivatives on a box; a point
template<class T> static inline T zterm(const T&Z,const T&a,const T&b,const T&g,const T&k,bool isc,double vc,Mode m){
  if(isc) return T(vc);
  if(m==NAT && val(a).lo>=0 && val(b).lo>=0) return T(decLow(val(Z),val(a),val(b),val(g)));
  T y=pw(Z,0.0-k); return y*(a/Z+b); }
// plan: decide from the box values
static inline void decide(Plan&p,I Z1,I Z2,I Z3,I a1,I b1,I a2,I b2,I a3,I b3,I g){
  auto f=[&](I Z,I a,I b,bool&c,double&v){ c=false; if(a.lo>=0&&b.lo>=0&&!(Z.lo>0.4*Z.hi)){ c=true; v=decLow(Z,a,b,g); } };
  f(Z1,a1,b1,p.c1,p.v1); f(Z2,a2,b2,p.c2,p.v2); f(Z3,a3,b3,p.c3,p.v3); }
template<class T> static void model(const T&g,const T&R,const T&E,const T&lam,const T&s,const T&u,const T&al,const T&be,const T&x,const T&y,const T&Kf,Plan&p,Mode m,bool mk,Out<T>&o,bool wantX=true){
  T k=1.0-g, P=1.0-2.0*g, eta=lam*E, lR=lam*R, rho=lam*lR;
  if(m==NAT){ val(P).lo=std::max(val(P).lo,0.0); }
  T s2R=R*(s*s), B=s2R+u*u, h=E*(s*u), Q=B+h, A=Q+h, V=u+s*(E-lR), D=E*E-R, om=1.0-eta;
  T Ap=pw(A,0.0-k), Bp=pw(B,0.0-k), Qp=pw(Q,0.0-k), ks2=2.0*(k*s);
  o.Fa=(s*(E-lR)+om*u)*Ap+(u-lam*(R*s))*Bp; o.Fb=V*Qp;
  T Aq=Ap/A, Bq=Bp/B, Qq=Qp/Q;
  o.Ja=2.0*(Aq*D-Bq*R); T c2=om+rho; o.Jb=Qq*(V*V-R-c2*Q);
  o.Ga=ks2*(Aq*D-Bq*R)+P*(om*Ap+Bp); o.Gb=Qq*(k*(V*(E*s+2.0*u))-Q);
  if(!wantX) return;
  T ab=al*be, Z3=R*(x*y)+ab, Z2=Z3+E*(al*y), Z1=Z2+E*(x*be);
  if(m!=ADM){ I alt=val(R)*(val(x)*val(y))+val(E)*(val(al)+val(be))+val(ab)*(1.0-2.0*val(eta)); val(Z1)=meet(val(Z1),alt); }
  T a1=k*(R-E*E), b1=g*(om-eta+rho), kR=k*R, b2=g*c2, b3=g*(1.0+rho);
  if(mk) decide(p,val(Z1),val(Z2),val(Z3),val(a1),val(b1),val(kR),val(b2),val(kR),val(b3),val(g));
  o.Xa=zterm(Z1,a1,b1,g,k,p.c1,p.v1,m)+zterm(Z3,kR,b3,g,k,p.c3,p.v3,m); o.Xb=zterm(Z2,kR,b2,g,k,p.c2,p.v2,m);
  T c=g*(lam*(p.cK?T(p.vK):Kf)); o.Ca=c*o.Fa; o.Cb=c*o.Fb;
}
