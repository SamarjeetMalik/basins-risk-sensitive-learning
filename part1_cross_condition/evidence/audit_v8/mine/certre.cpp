// Re-proves the SAVED boxes of a certificate with my own formulas (core.h), in the certificate's coordinates, label by label.
// Box coordinates (kappa,tau,eta,om,u,ep,v,p).  Normaliser N = om+kappa, om/N = p, kappa/N = 1-p.  Z2 replaced by Z1 (orientation-free).
#include "core.h"
#include <vector>
#include <cstdio>
#include <cstdlib>
static double MARGIN;
struct B8{double l[8],h[8];};
static int evalc(const B8&b,int want,Out&o){
  I k(b.l[0],b.h[0]),tau(b.l[1],b.h[1]),eta(b.l[2],b.h[2]),om(b.l[3],b.h[3]),u(b.l[4],b.h[4]),ep(b.l[5],b.h[5]),v(b.l[6],b.h[6]),p(b.l[7],b.h[7]);
  if(om.hi<=.25&&u.hi<=.25) return 5; I S=u+ep; if((om+S).lo>=4) return 5;
  // om(1-p) = kappa p : reject if impossible
  I r=om*(I(1)-p)-k*p; if(r.lo>0||r.hi<0) return 5;
  if(want==5) return 0;
  I qa=u*ep, qb=sqr(S)*I(.25); I qm = (ep.hi<=u.lo)?qa:(ep.lo>=u.hi?qb:I(std::min(qa.lo,qb.lo),std::max(qa.hi,qb.hi)));
  I q=pos(v*qm); I pm=pos(I(1)-p);
  I N=om+k; double uphi=exp(-(I(k.hi)*log(I(k.hi)))).hi;         // N >= kappa and -x ln x increases on [0,1/e]
  if(N.lo>0){ double c=exp(-(I(k.hi)*log(I(std::min(N.lo,1.0))))).hi; uphi=std::min(uphi,c);}
  double l2=exp(-(I(k.hi)*log(I(std::max(N.hi,1.0))))).lo; I np(l2,uphi);
  double okl=0; if(om.lo>0) okl=inv(I(k.hi)/I(om.lo)).lo; if(p.lo>0&&p.lo<1) okl=std::max(okl,(I(p.lo)/(I(1)-I(p.lo))).lo);
  o=core(k,tau,eta,om,u,S,q,ep.lo,p,pm,np,okl,inv(I(k.hi)).lo,false,I(0),I(0));
  if(want==2) return o.g>0?2:0; return o.W>MARGIN?4:0; }
int main(int ac,char**av){ // file.bin n margin part nparts maxdepth [force]
  FILE*f=fopen(av[1],"rb"); long n=atol(av[2]); MARGIN=atof(av[3]); int part=atoi(av[4]),np=atoi(av[5]),md=atoi(av[6]); int force=ac>7?atoi(av[7]):0; double sc[8]={.051,.5,1,4,4,4,1,1};
  std::vector<double> d(17*n); if((long)fread(d.data(),8,17*n,f)!=17*n) return 1;
  long done=0,fail=0,direct=0,sub=0,bylab[6]={0}; long fl[6]={0};
  for(long i=part;i<n;i+=np){ B8 r; for(int j=0;j<8;j++){r.l[j]=d[17*i+j];r.h[j]=d[17*i+8+j];} int lab=(int)d[17*i+16]; if(force) lab=force;
    struct E{B8 b;int d;}; std::vector<E> st{{r,0}}; bool ok=true; int cnt=0;
    while(!st.empty()){ E e=st.back(); st.pop_back(); Out o; cnt++; if(evalc(e.b,lab,o)) continue; if(e.d>=md){ok=false;break;}
      int best=0;double ww=-1; if(lab==5||e.d%3==2){ for(int j=0;j<8;j++){double w=(e.b.h[j]-e.b.l[j])/sc[j]; if(w>ww){ww=w;best=j;}} }
      else { double bs=-1e300; for(int j=0;j<8;j++){ if(!(e.b.h[j]>e.b.l[j])) continue; E x=e,y=e; double m=.5*(e.b.l[j]+e.b.h[j]); x.b.h[j]=m;y.b.l[j]=m; Out p,q; int a=evalc(x.b,lab,p),c=evalc(y.b,lab,q);
          auto val=[&](int cc,Out&o){double t=cc?20:(lab==2?o.g:o.W); return std::max(std::min(t,20.0),-1e6);}; double s=val(a,p)+val(c,q); if(s>bs){bs=s;best=j;} } }
      double m=.5*(e.b.l[best]+e.b.h[best]); E x=e,y=e; x.b.h[best]=m;y.b.l[best]=m;x.d++;y.d++; st.push_back(x);st.push_back(y); }
    done++; bylab[lab]++; if(!ok){fail++;fl[lab]++; if(fail<=2&&!force){printf("FAIL label %d:",lab);for(int j=0;j<8;j++)printf(" [%.9g,%.9g]",r.l[j],r.h[j]);printf("\n");}} else if(cnt==1) direct++; sub+=cnt; }
  printf("part %d/%d margin %g: boxes %ld (labels 2:%ld 4:%ld 5:%ld), proved whole %ld, evaluations %ld, FAILED %ld (2:%ld 4:%ld 5:%ld)\n",part,np,MARGIN,done,bylab[2],bylab[4],bylab[5],direct,sub,fail,fl[2],fl[4],fl[5]); }
