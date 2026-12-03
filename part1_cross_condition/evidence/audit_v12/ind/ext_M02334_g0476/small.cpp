// The low-dimensional parts, with r = (1-s)/(l s), m = (1-s)/(eta s).
//  W   gamma<=1/2, omega<=0.1, m<=1.02: the tau bracket of -eta^(2k) f' is > 0.  (m>=1.02 and the other bracket are done by hand.)
//      m = B h, omega = B^2 (1-h^2); both eta = 0 and eta = 1 (the bracket is affine in eta).   coordinates (gamma, B, h)
//  V RMIN LMAX   gamma<=0.47, e<=sqrt(10), l<=LMAX, e l<=1, r>=RMIN: no saddle (both brackets of -r^(2k) phi' are > 0).   (gamma, e, l, v=1/r)
//  U RMAX MULT   gamma<=0.47, e<=sqrt(10), e l<=1, r in [0,RMAX]: chi >= 0 or chi' != 0 or chi'' < 0, chi = m(r) phi', m = (1+r)^(2+2k) (MULT r), b^(1+k) (b), q^(1+k) (q),
//      a^(1+k) (a) or 1 (one: negative control).   (gamma, tau, e, l, r); chi and its r-derivatives are affine in tau and in l, so all four corners are used
#include "iv.hpp"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <thread>
#include <mutex>
#include <chrono>
static inline I operator*(double c,I b){ return I(c)*b; } static inline I operator+(double c,I b){ return I(c)+b; } static inline I operator-(double c,I b){ return I(c)-b; }
static const double E0=3.1622776601683800, G1=0.476; static double RR=22, LM=1; static char CS; static std::string MUL="b";
struct Box{ double lo[5],hi[5]; int dep; };
struct J{ I v,a,b; };                                      // value, first and second r-derivative
static inline J operator*(const J&x,const J&y){ return {x.v*y.v, x.a*y.v+x.v*y.a, x.b*y.v+2.0*(x.a*y.a)+x.v*y.b}; }
static inline J operator+(const J&x,const J&y){ return {x.v+y.v,x.a+y.a,x.b+y.b}; }
static inline J sc(I c,const J&x){ return {c*x.v,c*x.a,c*x.b}; }
static inline I sqr(I x){ double m=std::max(std::fabs(x.lo),std::fabs(x.hi)); double n=(x.lo<=0&&x.hi>=0)?0.0:std::min(std::fabs(x.lo),std::fabs(x.hi)); double l=dn(n*n); return I(l<0?0:l,up(m*m)); }
static inline J quo(const J&x,const J&y){ J r; r.v=x.v/y.v; r.a=(x.a-r.v*y.a)/y.v; r.b=(x.b-2.0*(r.a*y.a)-r.v*y.b)/y.v; return r; }
static inline J powj(const J&x,I p){ J r; r.v=pw(x.v,p); I f=r.v/x.v; r.a=p*(f*x.a); r.b=p*((p-I(1.0))*((f/x.v)*sqr(x.a))+f*x.b); return r; }
static int ev(const Box&b){
  BAD=false; I g(b.lo[0],b.hi[0]), k=1.0-g, P=pos(1.0-2.0*g);
  if(CS=='W'){ I B(b.lo[1],b.hi[1]),h(b.lo[2],b.hi[2]); I om=sqr(B)*pos(1.0-sqr(h)); if(om.lo>0.1000001) return 5; if((B*h).lo>1.020001) return 5; om=I(om.lo,std::min(om.hi,0.1));
    I m=B*h, t=B+2.0*h; double th=std::max(t.hi,1e-50), Bh=std::max(B.hi,1e-50); I c=pw(I(th),-(1.0+k))*pw(I(Bh),-g)*(1.0-om); I br=I(c.lo)-pos(1.0-sqr(h));
    double q=0; if(B.lo>1e-9) q=std::max(0.0,(pw(B/t,k)).lo); if(BAD) return 0;
    I T0=2.0*(k*br)+P*(1.0+I(q)), T1=2.0*(k*(br*(1.0+m)))+P; return (T0.lo>0&&T1.lo>0&&std::isfinite(T0.lo)&&std::isfinite(T1.lo))?2:0; }
  if(CS=='V'){ I e(b.lo[1],b.hi[1]),l(b.lo[2],b.hi[2]),v(b.lo[3],b.hi[3]); if((e*l).lo>1) return 5; I w=v*(v+l), b_=1.0+sqr(v), q=b_+e*v, a=q+e*v;
    I A=pw(a,-k),Bp=pw(b_,-k); I ga=A*(2.0*(k*(sqr(e)-I(1.0))*w)/a+P*clampI(1.0-e*l,0,1))-Bp*(2.0*(k*w)/b_-P); I gb=k*(1.0+(e-l)*v)*(e*v+I(2.0))-q;
    return (!BAD&&ga.lo>0&&gb.lo>0&&std::isfinite(ga.lo))?2:0; }
  I tau(b.lo[1],b.hi[1]),e(b.lo[2],b.hi[2]),l(b.lo[3],b.hi[3]),r(b.lo[4],b.hi[4]); if((e*l).lo>1) return 5;
  I one(1.0),zz(0.0),two(2.0),r2=sqr(r),er=e*r; J jb{one+r2,two*r,two}, jq{one+er+r2,two*r+e,two}, ja{one+2.0*er+r2,two*(r+e),two}; I p1=1.0+k;
  J wa,wb,wq,u{one,zz,zz};                                   // weights m/a^(1+k), m/b^(1+k), m/q^(1+k)
  if(MUL=="b"){ wb=u; wa=powj(quo(jb,ja),p1); wq=powj(quo(jb,jq),p1); }
  else if(MUL=="q"){ wq=u; wa=powj(quo(jq,ja),p1); wb=powj(quo(jq,jb),p1); }
  else if(MUL=="r"){ J jr{sqr(one+r),two*(one+r),two}; wa=powj(quo(jr,ja),p1); wb=powj(quo(jr,jb),p1); wq=powj(quo(jr,jq),p1); }
  else if(MUL=="a"){ wa=u; wb=powj(quo(ja,jb),p1); wq=powj(quo(ja,jq),p1); }
  else { wa=powj(ja,-p1); wb=powj(jb,-p1); wq=powj(jq,-p1); }
  double lo3[3]={1e300,1e300,1e300},hi3[3]={-1e300,-1e300,-1e300}; I E2=sqr(e)-one;
  for(double L:{b.lo[3],b.hi[3]}){ I li(L); J w{one+li*r,li,zz}; J na=sc(2.0*(k*E2),w)+sc(P*(one-e*li),ja), nb=sc(2.0*k,w)+sc(-P,jb);
    J pA{r+e-li,one,zz},pB{e+two*r,two,zz}; J nq=sc(k,pA*pB)+sc(I(-1.0),jq);
    J X=wa*na+sc(I(-1.0),wb*nb), Y=wq*nq; const I xs[3]={X.v,X.a,X.b}, ys[3]={Y.v,Y.a,Y.b};
    for(double t:{b.lo[1],b.hi[1]}){ I T(t),W=pos(1.0-2.0*T); for(int i=0;i<3;i++){ I z=-(T*xs[i]+W*ys[i]); lo3[i]=std::min(lo3[i],z.lo); hi3[i]=std::max(hi3[i],z.hi); } } }
  if(BAD) return 0; for(int i=0;i<3;i++) if(!std::isfinite(lo3[i])||!std::isfinite(hi3[i])) return 0;
  if(lo3[0]>=0) return 2; if(lo3[1]>0||hi3[1]<0) return 3; if(hi3[2]<0) return 4; return 0; }
int main(int argc,char**argv){ CS=argv[1][0]; int n=0; Box b; b.dep=0; double maxb=1e10; int nt=4;
  if(CS=='W'){ n=3; b={{0,0,0},{0.5,1.07,1},0}; }
  if(CS=='V'){ RR=atof(argv[2]); LM=atof(argv[3]); n=4; b={{0,0,0,0},{G1,E0,LM,up(1/RR)},0}; }
  if(CS=='U'){ RR=atof(argv[2]); MUL=argv[3]; if(argc>4) maxb=atof(argv[4]); n=5; b={{0,0,0,0,0},{G1,0.5,E0,1,RR},0}; }
  Box b0=b; double wt[5]={1,1,1,1,1}; if(CS=='U'){ wt[0]=0.6; wt[1]=0.25; wt[2]=1.5; wt[3]=0.15; wt[4]=6; }
  auto t0=std::chrono::steady_clock::now(); std::vector<Box> st{b}; std::mutex mu; int busy=0; long long c[6]={0,0,0,0,0,0},nev=0,open=0; int dm=0; bool stop=false;
  auto work=[&]{ std::vector<Box> L; while(true){ { std::unique_lock<std::mutex> lk(mu); if(stop) return; if(st.empty()){ if(busy==0) return; lk.unlock(); std::this_thread::yield(); continue; } L.push_back(st.back()); st.pop_back(); busy++; }
      long long cc[6]={0,0,0,0,0,0},ne=0,op=0; int d=0; int bud=2000; while(!L.empty()&&bud-->0){ Box x=L.back(); L.pop_back(); int k=ev(x); ne++; d=std::max(d,x.dep); if(k){ cc[k]++; continue; } if(x.dep>150){ op++; continue; }
        double wm=-1; int j=0; for(int i=0;i<n;i++){ double w=wt[i]*(x.hi[i]-x.lo[i])/(b0.hi[i]-b0.lo[i]); if(w>wm){wm=w;j=i;} } double m=0.5*(x.lo[j]+x.hi[j]); Box y=x; x.dep++; y.dep++; x.hi[j]=m; y.lo[j]=m; L.push_back(x); L.push_back(y); }
      std::lock_guard<std::mutex> lk(mu); for(auto&q:L) st.push_back(q); L.clear(); for(int i=0;i<6;i++) c[i]+=cc[i]; nev+=ne; open+=op; dm=std::max(dm,d); busy--; if(nev>maxb) stop=true; } };
  std::vector<std::thread> th; for(int i=0;i<nt;i++) th.emplace_back(work); for(auto&t:th) t.join(); open+=st.size();
  for(size_t q=0;q<st.size()&&q<400;q+=(st.size()/8+1)){ printf("open dep %d:",st[q].dep); for(int i=0;i<n;i++) printf(" [%.6g,%.6g]",st[q].lo[i],st[q].hi[i]); printf("\n"); } printf("case"); for(int i=1;i<argc;i++) printf(" %s",argv[i]); printf(" box"); for(int i=0;i<n;i++) printf(" [%.17g,%.17g]",b0.lo[i],b0.hi[i]);
  printf("\nboxes evaluated %lld, certified: >0 or chi>=0 %lld, chi'!=0 %lld, chi''<0 %lld, empty %lld; depth %d open %lld sec %.1f\nVERDICT %s\n",nev,c[2],c[3],c[4],c[5],dm,open,std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(),open?"NOT CERTIFIED":"CERTIFIED"); }
