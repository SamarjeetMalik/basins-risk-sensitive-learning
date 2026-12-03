// Independent proof of the near region in NON-redundant coordinates, two charts, two orientations.
// chart 1: om = kappa t,      t in [0,T],  coordinates (kappa,t,tau,eta,u,d,m);      N = kappa
// chart 2: kappa = om sg, sg in [0,1/T],   coordinates (sg,om,tau,eta,u,d,m);        N = om
// max(al,be) = u+d (d>=0), min = m in [0,u+d].  orientation 0: al = max; 1: al = min.   region om+al+be < 4, om > 1/4 or u > 1/4.
// Certify on every box: no point, or g > 0, or W/kappa > MARGIN.   f > 0 is NOT assumed.
#include "core.h"
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <ctime>
static const double T0=4, ZM=4; static double KM=0.051;
static double MARGIN; static int chart,orient; static int NEG=0;
struct B7 { double l[7],h[7]; int dep; };
static I phi(const I&x){ // enclosure of -x ln x, x in [0,..]: increasing on [0,1/e], decreasing after
  auto f=[](double a)->I{ if(a<=0) return I(0); return -(I(a)*logp(a)); };
  I a=f(x.lo),b=f(x.hi); double lo=std::min(a.lo,b.lo), hi=std::max(a.hi,b.hi); if(x.lo<0.368&&x.hi>0.3678) hi=std::max(hi,0.36788); return I(lo,hi); }
static int eval(const B7&b,Out&o){
  I c0(b.l[0],b.h[0]),c1(b.l[1],b.h[1]),tau(b.l[2],b.h[2]),eta(b.l[3],b.h[3]),u(b.l[4],b.h[4]),d(b.l[5],b.h[5]),m(b.l[6],b.h[6]);
  I k,om,wN,kN,np; double okl,ikl;
  if(chart==1){ k=c0; om=k*c1; om=pos(om); wN=c1; kN=I(1); np=exp(phi(k)); okl=c1.lo; ikl=inv(I(k.hi)).lo; }
  else { om=c1; k=pos(om*c0); if(k.lo>KM) return 5; k.hi=std::min(k.hi,KM); wN=I(1); kN=c0; np=exp(c0*phi(om)); okl=inv(I(c0.hi)).lo; ikl=inv(I(k.hi)).lo; }
  if(om.hi<=0.25&&u.hi<=0.25) return 5;
  I M=u+d, S=M+m; if((om+S).lo>=ZM) return 5; if(m.lo>M.hi) return 5;
  m.hi=std::min(m.hi,M.hi); S=M+m;
  if(S.hi>ZM) S.hi=ZM; if(M.hi>ZM) M.hi=ZM;
  I q=pos(M*m); I al=orient?m:M, be=orient?M:m;
  double epl=(d+m).lo; if(epl<0) epl=0;
  o=core(k,tau,eta,om,u,S,q,epl,wN,kN,np,okl,ikl,true,al,be);
  if(o.g>0 && !(NEG&1)) return 2; if(o.W>MARGIN && !(NEG&2)) return 4; return 0; }
int main(int ac,char**av){
  chart=atoi(av[1]); orient=atoi(av[2]); MARGIN=atof(av[3]); int part=atoi(av[4]), nparts=atoi(av[5]); long maxb=atol(av[6]); if(ac>7) NEG=atoi(av[7]);
  B7 r; double L1[7]={0,0,0,0,0.25,0,0},H1[7]={KM,T0,.5,1,4,4,4}; double L2[7]={0,0,0,0,0,0,0},H2[7]={1/T0,4,.5,1,4,4,4};
  for(int i=0;i<7;i++){ r.l[i]=chart==1?L1[i]:L2[i]; r.h[i]=chart==1?H1[i]:H2[i]; } r.dep=0;
  double W0[7]; for(int i=0;i<7;i++) W0[i]=r.h[i]-r.l[i];
  // static partition: eta range cut into nparts equal pieces (endpoints j/nparts, shared exactly)
  r.l[3]=(double)part/nparts; r.h[3]=(double)(part+1)/nparts;
  std::vector<B7> st{r}; long n[6]={0}; long nev=0,open=0; int dm=0; double vol=0; clock_t t0=clock(); double mn=1e9;
  B7 ex; 
  while(!st.empty()){
    B7 b=st.back(); st.pop_back(); Out o; int c=eval(b,o); nev++; dm=std::max(dm,b.dep);
    if(c){ n[c]++; double v=1; for(int i=0;i<7;i++) v*=(b.h[i]-b.l[i])/W0[i]; vol+=v; if(c==4) mn=std::min(mn,o.W); continue; }
    if(b.dep>=160||nev>maxb){ open++; ex=b; if(nev>maxb) break; continue; }
    int best=-1; double bs=-1e300; int wid=0; double ww=-1;
    for(int i=0;i<7;i++){ double w=(b.h[i]-b.l[i])/W0[i]; if(w>ww){ww=w;wid=i;} }
    if(b.dep%6==5) best=wid; else { bool useg=(b.dep%3==0); double base=-1e300;
      for(int i=0;i<7;i++){ double w=(b.h[i]-b.l[i])/W0[i]; if(w<1e-4*ww) continue; B7 x=b,y=b; double mid=.5*(b.l[i]+b.h[i]); x.h[i]=mid; y.l[i]=mid; Out p,q; int cx=eval(x,p),cy=eval(y,q); nev+=2;
        double sc=0; auto val=[&](int cc,const Out&a){ if(cc) return useg?2.0:20.0; double t=useg?a.g:a.W; if(t<-1e3) t=-1e3-std::log(-t>1e300?1e300:-t); return std::min(t,useg?2.0:20.0); };
        double a1=val(cx,p),a2=val(cy,q); sc=a1+a2; if(sc>bs+1e-12){bs=sc;best=i;} } (void)base;
      if(best<0||bs<-1990) best=wid; }
    double mid=.5*(b.l[best]+b.h[best]); B7 x=b,y=b; x.h[best]=mid; y.l[best]=mid; x.dep=y.dep=b.dep+1; st.push_back(x); st.push_back(y); }
  printf("chart %d orient %d margin %g eta part %d/%d: evals %ld depth %d ; none %ld, g>0 %ld, W>m %ld, OPEN %ld (stack left %zu) ; volume covered %.17g of %.17g ; smallest certified W/kappa bound %.6f ; %.1fs  %s\n",
    chart,orient,MARGIN,part,nparts,nev,dm,n[5],n[2],n[4],open,st.size(),vol,1.0/nparts,mn,(double)(clock()-t0)/CLOCKS_PER_SEC,(open==0&&st.empty())?"PROVED":"NOT PROVED");
  if(open){ printf("  example open:"); for(int i=0;i<7;i++) printf(" [%.6g,%.6g]",ex.l[i],ex.h[i]); Out o; eval(ex,o); printf(" g %.4g W %.4g\n",o.g,o.W);} }
