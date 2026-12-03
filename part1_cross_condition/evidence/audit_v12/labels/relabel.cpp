// Re-proves saved labels with the audit's own formulas (model.hpp) and arithmetic (iv.hpp), cutting boxes when needed, and checks that the boxes
// exactly fill the expected starting box.  stdin: int64 n, int64 D, n*D doubles lo, n*D doubles hi, n int8 codes.
// Usage: relabel CASE MARGIN THREADS MAXCHECK SEED TILE root_lo0 root_hi0 ...   (MAXCHECK 0 = all boxes; otherwise a random sample; TILE 1 = check the filling)
#include "model.hpp"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <random>
#include <chrono>
static char CS; static bool V2; static std::string NAME; static double M0; static int D;
struct Rec{ double lo[7],hi[7]; int8_t code; };
struct Bx{ double lo[7],hi[7]; };
template<class T> struct Arg{ T g,R,E,lam,s,u,al,be,x,y,Kf; };
static inline double lin(double t,double a,double b){ return (I(t)*I(a)+pos(1.0-2.0*I(t))*I(b)).lo; }
static inline I sqr(I x){ double m=std::max(std::fabs(x.lo),std::fabs(x.hi)); double n=(x.lo<=0&&x.hi>=0)?0.0:std::min(std::fabs(x.lo),std::fabs(x.hi)); double l=dn(n*n); return I(l<0?0:l,up(m*m)); }
static const double TH[]={1.0,0.0,0.5,0.2,0.1,0.05,0.02,0.005,0.001,2e-4};
// Six variables v = all coordinates except tau.  H, L, B use raw units (lam = 1); P and C use l and eta as units.
template<class T> static void chart(const T*v,Arg<T>&a,Plan&p,Mode m,bool mk){
  const T&g=a.g; a.g=v[0]; T k=1.0-g; T low,high,bl,bh; auto cl=[&](T&t){ if(m!=PT) val(t)=clampI(val(t),0.0,1.0); };
  bool sw=(CS=='H'||CS=='L'||CS=='B');
  if(sw){ a.lam=T(1.0); if(CS=='L'){ a.R=v[2]*v[2]; a.E=v[1]*v[2]; } else { a.E=v[1]; a.R=v[2]*(v[1]*v[1]); } a.s=v[3]; T d=1.0-a.s; cl(d); a.u=d; low=a.s*v[4]; bl=d+a.s*(1.0-v[4]);
    if(CS=='B'){ high=v[5]; bh=1.0-high; } else { bh=d*(1.0-v[5]); cl(bh); high=1.0-bh; } cl(bl); cl(bh); cl(low); cl(high); }
  else if(CS=='P'){ a.R=T(1.0); a.E=v[1]; a.lam=v[2]; a.u=v[3]; a.s=1.0-a.lam*a.u; cl(a.s); bl=a.u+(5.0-a.u)*v[4]; bh=a.u*v[5]; low=1.0-a.lam*bl; high=1.0-a.lam*bh; cl(low); cl(high); }
  else { a.lam=v[1]; a.R=v[2]; a.E=T(1.0); a.u=v[3]; a.s=1.0-a.lam*a.u; cl(a.s); bl=a.u+(6.4-a.u)*v[4]; bh=6.4*v[5]; low=1.0-a.lam*bl; high=1.0-a.lam*bh; cl(low); cl(high); }
  I s=val(a.s), gi=val(g), ki=1.0-gi;
  if(sw){ T wh=v[4]*high; I W=val(wh); if(mk){ p.cK=!(W.lo>0.4*W.hi)||!(s.lo>0.4*s.hi)||!(W.lo>1e-20)||!(s.lo>1e-20); if(p.cK){ I S(std::min(std::max(s.hi,1e-50),1.0)), Wh(std::min(std::max(W.hi,1e-50),1.0)); p.vK=std::max(0.0,exp(-(gi*log(S))-ki*log(Wh)).lo); } }
    if(!p.cK) a.Kf=pw(a.s,0.0-g)*pw(wh,0.0-k); }
  else { T xy=low*high; I W=val(xy), H=val(high); if(mk){ p.cK=!(W.lo>0.4*W.hi)||!(s.lo>0.01); if(p.cK){ I S(std::min(std::max(s.hi,1e-50),1.0)), Hh(std::min(std::max(H.hi,1e-50),1.0)); p.vK=std::max(0.0,exp(-(gi*log(S))-ki*log(Hh)).lo); } }
    if(!p.cK) a.Kf=pw(a.s,1.0-2.0*g)*pw(xy,0.0-k); }
  if(V2){ a.al=bh; a.be=bl; a.x=high; a.y=low; } else { a.al=bl; a.be=bh; a.x=low; a.y=high; }
}
static int plainSplit(const Bx&b,const Rec&r0){ double wm=-1; int j=0; for(int i=0;i<D;i++){ double w=(b.hi[i]-b.lo[i])/std::max(r0.hi[i]-r0.lo[i],1e-300)*(1+0.01*i); if(b.hi[i]>b.lo[i]&&w>wm){wm=w;j=i;} } return j; }
// returns 1 proved, 2 proved with the mean-value form, 3 no point needed, 0 not yet (split = coordinate to cut)
static int cross(const Bx&b,const Rec&r0,int&split){
  int code=r0.code; BAD=false; I v[NV]; v[0]=I(b.lo[0],b.hi[0]); for(int i=1;i<NV;i++) v[i]=I(b.lo[i+1],b.hi[i+1]); double tl=b.lo[1],th=b.hi[1]; split=plainSplit(b,r0);
  if(code==5) return ((CS=='B'||CS=='C')&&b.lo[3]>b.hi[1])?1:0;
  if((CS=='B'||CS=='C')&&b.lo[3]>b.hi[1]) return 3;                         // omega > tau
  if(CS=='P'&&dn(b.lo[2]*b.lo[3])>1) return 3;
  if(code==6){ if(!(CS=='H'||CS=='L'||CS=='P')) return 0; I tau(tl,th),g=v[0],k=1.0-g,eta,rho; I A,B2; if(CS=='H'){ eta=v[1]; rho=v[2]*sqr(eta); if(!(b.lo[3]>=b.hi[1])) return 0; A=k*(sqr(eta)*(v[2]-tau)); }
      else { I e=v[1],l=v[2]; if(!(up(th*up(b.hi[2]*b.hi[2]))<=1)) return 0; eta=clampI(e*l,0,1); rho=sqr(l); A=k*(rho*(1.0-tau*sqr(e))); } B2=g*(1.0-eta+rho); double z=dn(A.lo+B2.lo); return (!BAD&&std::isfinite(z)&&z>up(M0))?1:0; }
  double mt=M0; if(CS=='P'||CS=='C'){ double L=std::min(CS=='P'?b.hi[3]:b.hi[2],1.0); I t=pw(I(L),2.0*(1.0-I(b.hi[0]))); mt=up(M0*std::min(t.hi,1.0)); }
  bool needF=(CS=='B'||CS=='C');
  Plan p; Arg<I> a; Out<I> o; chart(v,a,p,NAT,true); model(a.g,a.R,a.E,a.lam,a.s,a.u,a.al,a.be,a.x,a.y,a.Kf,p,NAT,true,o,code==4);
  if(BAD) return 0;
  double Fl=std::min(lin(tl,o.Fa.lo,o.Fb.lo),lin(th,o.Fa.lo,o.Fb.lo)), Fh=std::max(-lin(tl,-o.Fa.hi,-o.Fb.hi),-lin(th,-o.Fa.hi,-o.Fb.hi));
  if(std::isfinite(Fh)&&Fh<=0&&(code==1||code==4||needF)) return 1;
  if(code==2){ double Gl=std::min(lin(tl,o.Ga.lo,o.Gb.lo),lin(th,o.Ga.lo,o.Gb.lo)), Jl=std::min(lin(tl,o.Ja.lo,o.Jb.lo),lin(th,o.Ja.lo,o.Jb.lo)); if((std::isfinite(Gl)&&Gl>0)||(std::isfinite(Jl)&&Jl>0)) return 1; }
  if(code==4){ double Xl=std::min(lin(tl,o.Xa.lo,o.Xb.lo),lin(th,o.Xa.lo,o.Xb.lo)); double Kl=p.cK?p.vK:a.Kf.lo, C=0; if(Fl>0&&Kl>0) C=(a.g*(a.lam*I(Kl))*I(Fl)).lo; if(!(C>0))C=0; double X=dn(dn(Xl+C)-mt); if(std::isfinite(X)&&X>0) return 1; }
  // mean-value form of one function: code 1: -F;  code 2: G, J, and (B, C) G - nu F;  code 4: X0 + th*C - mt
  G6 V[NV]; for(int i=0;i<NV;i++){ V[i].v=v[i]; V[i].d[i]=I(1.0); }
  Arg<G6> A; Out<G6> O; Plan q=p; chart(V,A,q,ADM,false); model(A.g,A.R,A.E,A.lam,A.s,A.u,A.al,A.be,A.x,A.y,A.Kf,q,ADM,false,O,code==4); if(BAD) return 0;
  struct Combo{ const G6*a,*b,*c,*d; double w; bool sub; }; std::vector<Combo> cs;
  if(code==1) cs.push_back({nullptr,nullptr,&O.Fa,&O.Fb,1.0,true});
  if(code==2){ cs.push_back({&O.Ga,&O.Gb,nullptr,nullptr,0,false}); cs.push_back({&O.Ja,&O.Jb,nullptr,nullptr,0,false}); if(needF) for(double nu:{0.02,0.1,0.5,2.0}) cs.push_back({&O.Ga,&O.Gb,&O.Fa,&O.Fb,nu,true}); }
  if(code==4) for(double t:TH) cs.push_back({&O.Xa,&O.Xb,&O.Ca,&O.Cb,t,false});
  double best=-1e300; 
  for(auto&c:cs){ double worst=1e300; double loss[7]={0,0,0,0,0,0,0}; double ts[2]={tl,th}; int nt=tl==th?1:2; bool good=true;
    for(int t=0;t<nt;t++){ I T(ts[t]),W=pos(1.0-2.0*T); I g[NV]; double ce[NV]; I pc[NV]; I wgt=c.sub?I(-c.w):I(c.w);
      for(int i=0;i<NV;i++){ I d(0.0); if(c.a) d=T*c.a->d[i]+W*c.b->d[i]; if(c.c&&c.w>0) d=d+wgt*(T*c.c->d[i]+W*c.d->d[i]); g[i]=d; double lo=v[i].lo,hi=v[i].hi; if(d.lo>=0)ce[i]=lo; else if(d.hi<=0)ce[i]=hi; else { double x=(d.hi*lo-d.lo*hi)/(d.hi-d.lo); if(!(x>=lo))x=lo; if(!(x<=hi))x=hi; ce[i]=x; } pc[i]=I(ce[i]); }
      Arg<I> ac; Out<I> oc; chart(pc,ac,q,PT,false); model(ac.g,ac.R,ac.E,ac.lam,ac.s,ac.u,ac.al,ac.be,ac.x,ac.y,ac.Kf,q,PT,false,oc,code==4); if(BAD) return 0;
      auto pk=[&](const G6*z)->I{ return z==&O.Fa?oc.Fa:z==&O.Fb?oc.Fb:z==&O.Ga?oc.Ga:z==&O.Gb?oc.Gb:z==&O.Ja?oc.Ja:z==&O.Jb?oc.Jb:z==&O.Xa?oc.Xa:z==&O.Xb?oc.Xb:z==&O.Ca?oc.Ca:oc.Cb; };
      I f(0.0); if(c.a) f=T*pk(c.a)+W*pk(c.b); if(c.c&&c.w>0) f=f+wgt*(T*pk(c.c)+W*pk(c.d)); if(code==4) f=f-I(mt);
      for(int i=0;i<NV;i++){ I dx=v[i]-I(ce[i]); if(ce[i]==v[i].lo)dx.lo=0; if(ce[i]==v[i].hi)dx.hi=0; I e=g[i]*dx; f=f+e; int j=i==0?0:i+1; loss[j]=std::max(loss[j],std::max(std::fabs(g[i].lo),std::fabs(g[i].hi))*(v[i].hi-v[i].lo)*0.2-e.lo); }
      if(!(std::isfinite(f.lo)&&f.lo>0)) good=false; worst=std::min(worst,f.lo); }
    if(good) return 2;
    if(worst>best){ best=worst; double bl=-1; for(int i=0;i<7;i++) if(b.hi[i]>b.lo[i]&&std::isfinite(loss[i])&&loss[i]>bl){ bl=loss[i]; if(loss[i]>0) split=i; } } }
  return 0; }
static int other(const Bx&b,const Rec&r0,int&split){
  int code=r0.code; split=plainSplit(b,r0); BAD=false; I X[7]; for(int i=0;i<D;i++) X[i]=I(b.lo[i],b.hi[i]); I g=X[0],tau=X[1],k=1.0-g,P=pos(1.0-2.0*g); double ts[2]={b.lo[1],b.hi[1]};
  auto two=[&](I a,I c){ double z=std::min(lin(ts[0],a.lo,c.lo),lin(ts[1],a.lo,c.lo)); return (!BAD&&std::isfinite(z))?z:-1e300; };
  if(CS=='T'){ I eta=X[2],om=X[3],s,u; if(NAME=="T2"){ u=X[4]; s=clampI(1.0-eta*u,0,1); } else { s=X[4]; u=clampI(1.0-s,0,1)/eta; } I B=om*sqr(s)+sqr(u);
    if(code==5) return B.hi<0.0625?1:0; if(B.hi<0.0625) return 3; if(NAME=="T2"&&dn(b.lo[2]*b.lo[4])>1) return 3; if(code!=2) return 0;
    // brackets of -eta^(2k) f'/s^(..): times s, with m = u/s: A^(-1-k)[2k(1-om)s + P(1-eta)A] - B^(-1-k)[2k om s - P B], and Q^(-1-k)[k V (s+2u) - Q]
    I su=s*u,Q=B+su,A=Q+su,V=u+s*(1.0-eta*om); I a=pw(A,-k),c=pw(B,-k),q=pw(Q,-k); I br=(1.0-om)*(a/A)-om*(c/B); I ga=2.0*(k*s)*br+P*(clampI(1.0-eta,0,1)*a+c);
    if(BAD) return 0; I c2=1.0-eta+eta*eta*om; double G=two(ga,q*(k*V*(s+2.0*u)/Q-I(1.0)));
    // J: V^2 - om - c2 Q = s^2(a0^2-om-c2 om) + s u(2 a0 - c2) + u^2(1-c2), a0 = 1-eta om
    I a0=1.0-eta*om; I nj=sqr(s)*(sqr(a0)-om*(1.0+c2))+su*(2.0*a0-c2)+sqr(u)*(eta*a0)-om*(1.0-sqr(s)); double J=two(2.0*br,(q/Q)*nj); if(J<=0) J=two(2.0*br,(q/Q)*(sqr(V)-om-c2*Q));
    return (G>0||J>0)?1:0; }
  if(CS=='S'){ I e=X[2]; if(code!=2) return (code==5&&NAME=="SR"&&(e*X[3]).lo>1)?1:0;
    if(NAME=="SR"){ I l=X[3],v=X[4]; if((e*l).lo>1) return 3; I w=v*(v+l),B=1.0+sqr(v),q=B+e*v,A=q+e*v; I ga=pw(A,-k)*(2.0*(k*(sqr(e)-I(1.0))*w)/A+P*clampI(1.0-e*l,0,1))-pw(B,-k)*(2.0*(k*w)/B-P); I gb=pw(q,-k)*(k*(1.0+(e-l)*v)*(e*v+I(2.0))/q-I(1.0)); return two(ga,gb)>0?1:0; }
    I d=X[3],v=X[4],l=d*v,s=clampI(1.0-d,0,1),sv=s*v; if((e*l).lo>1) return 3; I B=1.0+sqr(sv),Q=B+e*sv,A=Q+e*sv,v2=sqr(v); I ga=pw(A,-k)*(2.0*(k*s*(sqr(e)-I(1.0))*v2)/A+P*clampI(1.0-e*l,0,1))-pw(B,-k)*(2.0*(k*s*v2)/B-P);
    I gb=pw(Q,-k)*(k*(1.0+(e-l)*sv)*(e*sv+I(2.0))/Q-I(1.0)); return two(ga,gb)>0?1:0; }
  // Q
  I e=X[2],a=X[3],r=X[4],z=X[5],c=X[6],l=r*a; bool emp=(e*l).lo>1||l.lo>1||(l*z).lo>1; if(code==5) return emp?1:0; if(emp) return 3;
  I eta=clampI(e*l,0,1),rho=sqr(l),s=clampI(1.0-l*z,0,1);
  if(code==6){ if(!(up(ts[1]*up(b.hi[2]*b.hi[2]))<=1)) return 0; I w=k*(rho*(1.0-tau*sqr(e)))+g*(1.0-eta+rho); return (!BAD&&w.lo>up(M0))?1:0; }
  if(code==2){ I h=e*(s*z),B=sqr(s)+sqr(z),Q=B+h,A=Q+h; if(!(B.lo>1e-30)) return 0; I ya=pw(A,-k),yb=pw(B,-k),yq=pw(Q,-k); I ga=2.0*(k*s)*((sqr(e)-I(1.0))*(ya/A)-yb/B)+P*(clampI(1.0-e*l,0,1)*ya+yb); I gb=yq*(k*(z+(e-l)*s)*(e*s+2.0*z)/Q-I(1.0)); return two(ga,gb)>0?1:0; }
  if(code!=4) return 0;
  I xl=clampI(1.0-a,0,1),dz=z*c,o=clampI(1.0-l*dz,0,1),q3=r*(xl*o)+dz,big=e*o,sm=e*(r*(dz*xl)),q2=q3+(V2?sm:big),q1=q2+(V2?big:sm); I c1=1.0-2.0*eta+rho,c2=1.0-eta+rho,c3=1.0+rho,e1=1.0-sqr(e);
  auto term=[&](I Z,I A,I B)->double{ if(A.lo>=0&&B.lo>=0) return decLow(Z,A,B,g); if(!(Z.lo>1e-30)) return -1e100; I y=pw(Z,-k); return std::max((y*(A/Z+B)).lo,(y*(A/Z)+y*B).lo); };
  auto comb=[&](I A1,I B1,I A2,I B2,I A3,I B3){ double ta=dn(term(q1,A1,B1)+term(q3,A3,B3)),tb=term(q2,A2,B2); return std::min(lin(ts[0],ta,tb),lin(ts[1],ta,tb)); };
  I zr(0.0); double T1=comb(k*e1,zr,k,zr,k,zr),T2=comb(zr,c1,zr,c2,zr,c3),Y=comb(r*k*e1,g*c1,r*k,g*c2,r*k,g*c3),R=-1e300; if(BAD) return 0;
  if(T1>1e-50&&T2>1e-50){ I t1(std::min(T1,1e50)),t2(std::min(T2,1e50)),ah(a.hi); R=exp(g*log(t2)+k*(log(t1)-2.0*log(ah))-k*log(k)).lo; }
  if(Y>0){ I n(std::min(std::max(up(a.hi*l.hi),1e-50),1.0)); R=std::max(R,dn(Y*exp(-(k*log(n))).lo)); }
  return (!BAD&&std::isfinite(R)&&R>up(M0))?1:0; }
struct J3{ I v,a,b; };
static inline J3 operator*(const J3&x,const J3&y){ return {x.v*y.v,x.a*y.v+x.v*y.a,x.b*y.v+2.0*(x.a*y.a)+x.v*y.b}; }
static inline J3 operator+(const J3&x,const J3&y){ return {x.v+y.v,x.a+y.a,x.b+y.b}; }
static inline J3 sc(I c,const J3&x){ return {c*x.v,c*x.a,c*x.b}; }
static inline J3 quo(const J3&x,const J3&y){ J3 r; r.v=x.v/y.v; r.a=(x.a-r.v*y.a)/y.v; r.b=(x.b-2.0*(r.a*y.a)-r.v*y.b)/y.v; return r; }
static inline J3 powj(const J3&x,I p){ J3 r; r.v=pw(x.v,p); I f=r.v/x.v; r.a=p*(f*x.a); r.b=p*((p-I(1.0))*((f/x.v)*sqr(x.a))+f*x.b); return r; }
static int uq(const Bx&bx,const Rec&r0,int&split){   // psi = q^(1+k) phi' (the paper's multiplier), quotient and chain rules, and all four corners in (tau, l)
  split=plainSplit(bx,r0); BAD=false; I g(bx.lo[0],bx.hi[0]),e(bx.lo[2],bx.hi[2]),l(bx.lo[3],bx.hi[3]),r(bx.lo[4],bx.hi[4]),k=1.0-g,P=pos(1.0-2.0*g);
  if(r0.code==5) return (e*l).lo>1?1:0; if((e*l).lo>1) return 3;
  I one(1.0),zz(0.0),tw(2.0),r2=sqr(r),er=e*r; J3 jb{one+r2,tw*r,tw},jq{one+er+r2,tw*r+e,tw},ja{one+2.0*er+r2,tw*(r+e),tw}; J3 wa=powj(quo(jq,ja),1.0+k),wb=powj(quo(jq,jb),1.0+k);
  double lo3[3]={1e300,1e300,1e300},hi3[3]={-1e300,-1e300,-1e300}; I E2=sqr(e)-one;
  for(double L:{bx.lo[3],bx.hi[3]}){ I li(L); J3 w{one+li*r,li,zz}; J3 na=sc(2.0*(k*E2),w)+sc(P*(one-e*li),ja),nb=sc(2.0*k,w)+sc(-P,jb),pA{r+e-li,one,zz},pB{e+tw*r,tw,zz},nq=sc(k,pA*pB)+sc(I(-1.0),jq);
    J3 Xx=wa*na+sc(I(-1.0),wb*nb); const I xs[3]={Xx.v,Xx.a,Xx.b},ys[3]={nq.v,nq.a,nq.b}; for(double t:{bx.lo[1],bx.hi[1]}){ I T(t),W=pos(1.0-2.0*T); for(int i=0;i<3;i++){ I z=-(T*xs[i]+W*ys[i]); lo3[i]=std::min(lo3[i],z.lo); hi3[i]=std::max(hi3[i],z.hi); } } }
  if(BAD) return 0; for(int i=0;i<3;i++) if(!std::isfinite(lo3[i])||!std::isfinite(hi3[i])) return 0;
  if(r0.code==2) return lo3[0]>=0?1:0; if(r0.code==3) return (lo3[1]>0||hi3[1]<0||hi3[2]<0)?1:0; return 0; }
static int test(const Bx&b,const Rec&r,int&sp){ if(NAME=="UQ") return uq(b,r,sp); if(CS=='T'||CS=='S'||CS=='Q') return other(b,r,sp); return cross(b,r,sp); }
// filling: at each node find a coordinate whose midpoint no box crosses, and recurse
static std::atomic<long long> leaves{0}; static std::atomic<int> thr{0}; static std::atomic<bool> tileBad{false}; static int MAXT;
static void fill(Rec*a,size_t n,Bx reg){
  while(true){ if(tileBad) return; if(n==0){ tileBad=true; return; }
    if(n==1){ for(int i=0;i<D;i++) if(a[0].lo[i]!=reg.lo[i]||a[0].hi[i]!=reg.hi[i]){ tileBad=true; return; } leaves++; return; }
    int j=-1; double mid=0; for(int i=0;i<D&&j<0;i++){ double m=0.5*(reg.lo[i]+reg.hi[i]); if(!(m>reg.lo[i]&&m<reg.hi[i])) continue; bool ok=true; for(size_t q=0;q<n;q++) if(a[q].lo[i]<m&&a[q].hi[i]>m){ ok=false; break; } if(ok){ j=i; mid=m; } }
    if(j<0){ tileBad=true; return; }
    size_t i=0,h=n; while(i<h){ if(a[i].hi[j]<=mid) i++; else { --h; std::swap(a[i],a[h]); } }
    Bx L=reg,R=reg; L.hi[j]=mid; R.lo[j]=mid;
    if(n>200000&&thr<MAXT){ thr++; std::thread t([=]{ fill(a,i,L); thr--; }); fill(a+i,n-i,R); t.join(); return; }
    if(i<n-i){ fill(a,i,L); a+=i; n-=i; reg=R; } else { fill(a+i,n-i,R); n=i; reg=L; } } }
int main(int argc,char**argv){ NAME=argv[1]; CS=NAME[0]; V2=NAME[1]=='2'; M0=atof(argv[2]); MAXT=atoi(argv[3]); long long mc=atoll(argv[4]); long long seed=atoll(argv[5]); int tile=atoi(argv[6]);
  int64_t n,d; auto rd=[&](void*p,size_t s){ if(fread(p,1,s,stdin)!=s){ printf("READ ERROR\n"); exit(2); } }; rd(&n,8); rd(&d,8); D=d; Bx root; for(int i=0;i<D;i++){ root.lo[i]=strtod(argv[7+2*i],0); root.hi[i]=strtod(argv[8+2*i],0); }
  std::vector<Rec> a(n); { std::vector<double> buf(1<<20); size_t chunk=(1<<20)/D; for(int pass=0;pass<2;pass++) for(int64_t i=0;i<n;){ size_t m=std::min<int64_t>(chunk,n-i); rd(buf.data(),m*D*8); for(size_t q=0;q<m;q++) for(int j=0;j<D;j++) (pass?a[i+q].hi[j]:a[i+q].lo[j])=buf[q*D+j]; i+=m; } std::vector<int8_t> cb(n); rd(cb.data(),n); for(int64_t i=0;i<n;i++) a[i].code=cb[i]; }
  long long cnt[8]={0}; for(auto&r:a) if(r.code>=0&&r.code<8) cnt[r.code]++; auto t0=std::chrono::steady_clock::now();
  std::vector<int64_t> pick; if(mc>0&&mc<n){ std::mt19937_64 R(seed); pick.resize(mc); for(auto&x:pick) x=R()%n; std::sort(pick.begin(),pick.end()); pick.erase(std::unique(pick.begin(),pick.end()),pick.end()); }
  int64_t N=pick.empty()?n:pick.size(); std::atomic<int64_t> next{0}; std::atomic<long long> ok{0},cut{0},mv{0},nodes{0},fail{0}; std::atomic<int> deep{0}; std::mutex mu; int shown=0;
  auto work=[&]{ std::vector<std::pair<Bx,int>> st; while(true){ int64_t i0=next.fetch_add(2000); if(i0>=N) return; long long lok=0,lc=0,lm=0,ln=0; for(int64_t ii=i0;ii<std::min(N,i0+2000);ii++){ const Rec&r=pick.empty()?a[ii]:a[pick[ii]]; Bx b; memcpy(b.lo,r.lo,56); memcpy(b.hi,r.hi,56); st.clear(); st.push_back({b,0}); bool good=true,cutm=false,mvf=false; long long nn=0;
        while(!st.empty()){ auto [x,dep]=st.back(); st.pop_back(); nn++; int sp=0; int t=test(x,r,sp); if(t){ if(t==2) mvf=true; continue; } if(dep>=60||nn>2000000){ good=false; break; } double m=0.5*(x.lo[sp]+x.hi[sp]); if(!(m>x.lo[sp]&&m<x.hi[sp])){ good=false; break; } cutm=true; int dd=deep; while(dep+1>dd&&!deep.compare_exchange_weak(dd,dep+1)); Bx y=x; x.hi[sp]=m; y.lo[sp]=m; st.push_back({x,dep+1}); st.push_back({y,dep+1}); }
        ln+=nn; if(good) lok++; else { fail++; std::lock_guard<std::mutex> lk(mu); if(shown++<5){ printf("  FAIL code %d",r.code); for(int j=0;j<D;j++) printf(" [%a,%a]",r.lo[j],r.hi[j]); printf("\n"); } } if(cutm) lc++; if(mvf) lm++; }
      ok+=lok; cut+=lc; mv+=lm; nodes+=ln; } };
  std::vector<std::thread> th; for(int i=0;i<MAXT;i++) th.emplace_back(work); for(auto&t:th) t.join();
  double s1=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
  printf("%s boxes %lld codes 1:%lld 2:%lld 3:%lld 4:%lld 5:%lld 6:%lld other:%lld | checked %lld re-proved %lld FAILED %lld | cut %lld used mean-value %lld deepest %d evaluations %lld sec %.1f",NAME.c_str(),(long long)n,cnt[1],cnt[2],cnt[3],cnt[4],cnt[5],cnt[6],(long long)n-cnt[1]-cnt[2]-cnt[3]-cnt[4]-cnt[5]-cnt[6],(long long)N,(long long)ok,(long long)fail,(long long)cut,(long long)mv,(int)deep,(long long)nodes,s1);
  if(tile){ t0=std::chrono::steady_clock::now(); thr=1; fill(a.data(),n,root); printf(" | filling %s (%lld leaves) sec %.1f",(!tileBad&&leaves==n)?"EXACT":"FAILED",(long long)leaves,std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()); }
  printf("\n"); return 0; }
