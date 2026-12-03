// Own lower bounds for g and W/kappa, derived from the definition of J (see REPORT.md, "independent proof").
// "Slope" numbers: an exact value is c + kappa*r; c and r are enclosed, and v encloses the value itself.  Products, inverses and
// (.)^-kappa propagate (c, r, v) automatically.  No hand-expanded polynomial (a1,q1,z1,mu,nu,n1,n2,...) is used.
#pragma once
#include "iv.h"
struct SV { I c,r,v; };

#pragma clang diagnostic ignored "-Wunused-function"
struct Ctx { I k;
  SV mk(const I&c,const I&r){ return {c,r,c+k*r}; }
  SV cst(const I&c){ return {c,I(0),c}; }
  SV add(const SV&a,const SV&b){ SV o{a.c+b.c,a.r+b.r,a.v+b.v}; o.v=meet(o.v,o.c+k*o.r); return o; }
  SV neg(const SV&a){ return {-a.c,-a.r,-a.v}; }
  SV mul(const SV&a,const SV&b){ SV o; o.c=a.c*b.c; I r1=a.c*b.r+a.r*b.v, r2=b.c*a.r+b.r*a.v; o.r=meet(r1,r2); o.v=meet(a.v*b.v,o.c+k*o.r); return o; }
  SV inv_(const SV&a){ SV o; o.c=inv(a.c); o.r=-(a.r/(a.v*a.c)); o.v=meet(inv(a.v),o.c+k*o.r); return o; }
  // l(Y) = (1 - Y^-kappa)/kappa = L*(1-e^{-z})/z with z = kappa L;  (1-e^{-z})/z decreases in z, value 1 at 0; l increases in Y
  I ellp(double y){ if(!(y>0)) return I(-INF,INF); if(y==INF) return I(-INF,INF); I L=logp(y);
      // z >= 0: 1 - z/2 <= phi(z) <= 1 ;   z <= 0: 1 - z/2 <= phi(z) <= 1 - z/2 + z^2/6 e^{-z}
      I z=k*L, hi_; I ph;
      double a=std::min(z.lo,0.0);  // most negative z
      double b=std::max(z.hi,0.0);
      I hiN=I(1)-I(a)*I(0.5)+sqr(I(a))/I(6)*expp(-a);
      I loP=I(1)-I(b)*I(0.5);
      ph=I(std::max(0.0,loP.lo),hiN.hi);
      return L*ph; }
  I ell(const I&Y){ I l=ellp(Y.lo),h=ellp(Y.hi); return I(l.lo,h.hi); }
  SV pw(const SV&Y){ SV o; o.c=I(1); o.r=-ell(Y.v); I e=exp(-(k*log(Y.v))); o.v=meet(e,o.c+k*o.r); return o; }
};
struct Out { double g, W; };
// N > 0 is a normaliser; wN = omega/N, kN = kappa/N, np encloses N^-kappa.  okl: lower bound of omega/kappa, ikl: lower bound of 1/kappa.
// S=al+be, ep=S-u lower bound epl, q = al be, xyS: enclosure of x y.  If orient: Z2 uses (al,y); otherwise Z2 is replaced by Z1 and its extra term dropped.
static Out core(const I&k,const I&tau,const I&eta,const I&om,const I&u,const I&S,const I&q,double epl,const I&wN,const I&kN,const I&np,double okl,double ikl,
                bool orient,const I&al,const I&be){
  Ctx C{k}; I one(1);
  I rho=k*eta*eta*om, c1=one+rho-I(2)*eta, c2=one+rho-eta, c3=one+rho;
  SV s=C.mk(one,-(eta*u)), E=C.cst(eta), O=C.cst(om), Uu=C.cst(u);
  I xyv=one-k*eta*S+k*k*eta*eta*q; xyv=meet(xyv,I(-INF,1)); SV xy{one,-(eta*S)+k*eta*eta*q,xyv};
  SV sg=C.mk(I(0),eta*om*s.v);
  SV kon=C.mk(I(0),one);                                                     // kappa itself
  SV ku2=C.mk(I(0),sqr(u));
  SV os2=C.mul(O,C.mul(s,s)), su=C.mul(s,Uu);
  SV A=C.add(C.add(os2,C.add(su,su)),ku2), Q=C.add(C.add(os2,su),ku2);
  SV M1=C.add(C.add(s,C.neg(sg)),C.mk(I(0),(one-eta)*u));
  SV V=C.add(C.add(s,C.neg(sg)),C.mk(I(0),u));
  SV Qu=C.add(C.add(s,C.neg(C.add(sg,sg))),C.mk(I(0),(I(2)-eta)*u));          // = 2V - s
  SV Z1=C.add(C.add(C.mul(O,xy),C.mk(I(0),q)),C.mk(S,-(I(2)*eta*q)));         // om xy + k q + S - 2 k eta q
  SV Ap=C.pw(A),Qp=C.pw(Q),Z1p=C.pw(Z1);
  SV Ai=C.inv_(A),Qi=C.inv_(Q),Z1i=C.inv_(Z1);
  I um=u-eta*om*s.v;
  I bb=wN*sqr(s.v)+kN*sqr(u); I bl=C.ell(bb), bp=exp(-(k*log(bb)));
  I Bp=np*bp;
  I sv=s.v;
  I fa=M1.v*Ap.v+k*um*Bp, fb=V.v*Qp.v;
  SV omk=C.mk(one,I(-1));                                                    // 1 - kappa
  SV MAu=C.mul(M1,C.add(M1,M1));                                             // M1*A_u, A_u = 2 M1
  // ---- g ----
  I ga=sv*(MAu.v*Ap.v*Ai.v-c1*Ap.v-c3*Bp+I(2)*k*kN*sqr(um)*Bp/bb)-eta*(one-I(2)*k)*fa;
  I gb=sv*(V.v*Qu.v*Qp.v*Qi.v-c2*Qp.v)-eta*(one-I(2)*k)*fb;
  // ---- W/kappa ----  constants of every group cancel except W0 (checked in check_identities.py)
  I p=one-I(2)*k;
  I xl=meet(xyv,I(0,1)); (void)xl;
  // ln(s^-p (xy)^-k) = kappa*Lp:  -ln s = kappa eta u [1,1/s],  -ln(xy) = kappa eta S [1, 1/min(x,y)] and min(x,y) >= 1 - kappa eta S
  I xm=one-k*eta*S; I Lp=p*eta*u*I(1,inv(sv).hi)+k*eta*S*I(1,inv(xm).hi); Lp=pos(Lp);
  I gf=eta*(one+(one-k)*Lp*I(1,exp(k*Lp).hi));
  auto r_c=[&](const I&c,const SV&Zp,const SV&Yp){ SV t=C.add(C.mul(omk,Zp),C.neg(C.mul(s,Yp))); // c*((1-k)Z^-k - s Y^-k): constant part 0
      I alt=I(0)-one-(one-k)*(-Zp.r)+eta*u+sv*(-Yp.r); return c*meet(t.r,alt); };
  SV T=C.mul(C.mul(s,MAu),C.mul(Ai,Ap));
  SV okm=C.mk(one,-om);
  SV T1=C.mul(okm,C.mul(Z1i,Z1p));
  I Ra=r_c(c1,Z1p,Ap)+T.r-T1.r;
  SV Tq=C.mul(C.mul(s,C.mul(V,Qu)),C.mul(Qi,Qp));
  I Rb;
  if(!orient) Rb=r_c(c2,Z1p,Qp)+Tq.r;
  else { I y=one-k*eta*be; I Z2=om*xyv+k*q+al*y; Z2=meet(Z2,I(0,INF)); double zh=Z2.hi;       // (1-k)c2 Z^-k + k om Z^{-1-k} decreases in Z
         SV Zp; Zp.c=one; Zp.r=-C.ell(I(zh)); Zp.v=exp(-(k*log(I(zh))));
         I den=I(om.lo)*I(xyv.hi)+I((k*q).hi)+I((al*y).hi); I chi2=(om.lo>0)?I(om.lo)/den:I(0);
         I r2=r_c(c2,Zp,Qp)+pos(I(chi2.lo)*Zp.v)+Tq.r;
         I r3=r_c(c2,Z1p,Qp)+Tq.r; Rb=I(std::max(r2.lo,r3.lo),INF); }
  // Q3/B group: N^-k * [ c3((1-k)zz^-k - s bb^-k) + k (wN/zz) zz^-k + 2 s k kN um^2 bb^{-1-k} ],  zz = wN xy + kN q, decreasing in zz
  I zz=wN*xyv+kN*q; double zh=zz.hi; I lz=C.ell(I(zh)), zp=exp(-(k*log(I(zh))));
  I den=I(wN.lo)*I(xyv.hi)+I((kN*q).hi); I chi=(wN.lo>0)?I(wN.lo)/den:I(0);
  I b1=eta*u-one+sv*bl-(one-k)*lz, b2=eta*u*bp-zp+bl-lz;
  I R4=c3*I(std::max(b1.lo,b2.lo))+pos(I(chi.lo)*zp)+pos(I(2)*sv*kN*sqr(um)*bp/bb);
  I R4l=np*I(R4.lo);
  I A0=om+I(2)*u, z=om+S, Q0=om+u;
  I w0a=(I(okl)+I(2)*I(epl)*I(ikl))/I((A0*z).hi), w0b=I(ikl)/I(Q0.hi);
  double ca=(I(std::max(0.0,w0a.lo))+Ra+R4l+gf*fa).lo, cb=(I(std::max(0.0,w0b.lo))+Rb+gf*fb).lo;
  // everything is affine in tau: the minimum of a lower bound tau*ca+(1-2tau)*cb is at an endpoint
  auto mix=[&](double a,double b){ double m=INF; for(double t:{tau.lo,tau.hi}){ I T_(t); I th=pos(I(1)-I(2)*T_); m=std::min(m,(T_*I(a)+th*I(b)).lo); } return m; };
  Out o; o.g=mix(ga.lo,gb.lo); o.W=mix(ca,cb); return o; }
