// Prints, for random boxes of each chart, the bounds that cross.cpp uses, so that fuzz.py can compare them with 60-digit values at points of the box.
#define main main_cross
#include "cross.cpp"
#undef main
#include <random>
int main(int argc,char**argv){ std::string cs=argv[1]; int n=atoi(argv[2]); int seed=atoi(argv[3]); bool near=argc>4; CS=cs[0]; V2=cs[1]=='2'; std::mt19937_64 R(seed); auto U=[&]{return std::uniform_real_distribution<double>(0,1)(R);};
  double L[7],H[7]; auto set=[&](int i,double l,double h){L[i]=l;H[i]=h;}; set(0,0,.5); const double E0=3.1622776601683800,G1=0.47;
  if(CS=='R'){ set(1,0,G1); set(2,1.0/64,1); set(3,0,1); set(4,0,1); set(5,0,1); set(6,0,1); }
  if(CS=='P'){ set(1,0,G1); set(2,0,E0); set(3,0,0.125); set(4,0,R2); set(5,0,1); set(6,0,1); }
  if(CS=='Q'){ set(1,0,G1); set(2,0,E0); set(3,0,1); set(4,0,0.125); set(5,0,R2); set(6,0,1); }
  if(CS=='B'){ set(0,0.1,0.5); set(1,G1,0.5); set(2,0.1,0.5); set(3,0.25,1); set(4,0,1); set(5,0,1); set(6,0,1); }
  if(CS=='C'){ set(0,0.1,0.5); set(1,G1,0.5); set(2,0.1,0.5); set(3,0,0.25); set(4,0,UF); set(5,0,1); set(6,0,1); }
  for(int it=0;it<n;it++){ Box b; b.dep=0; double sc=std::pow(10.0,-5*U()); for(int i=0;i<7;i++){ double w=(H[i]-L[i])*sc*U(); double c=U(); if(U()<.12)c=0; else if(U()<.12)c=1; double l=L[i]+c*(H[i]-L[i]-w); if(near&&U()<.97){ static const double nR[7]={.5,0,.3038,1,.8464,1,1}, nB[7]={.5,.47,.2254,1,.8548,1,1}, nP[7]={.5,.2,1.9,.1,.5,.01,.01}, nC[7]={.5,.48,.22,.2,.45,.01,.01}; const double*N=CS=='R'?nR:CS=='B'?nB:CS=='P'?nP:nC; w=(H[i]-L[i])*std::pow(10.0,-1-2*U()); l=N[i]-w*U(); } b.lo[i]=std::max(L[i],l); b.hi[i]=std::min(H[i],l+w); }
    double W0[7]; for(int i=0;i<7;i++)W0[i]=H[i]-L[i];
    DBG[0]=0; Res r=CS=='Q'?evalQ(b,W0):evalBox(b,W0);
    printf("%d",r.code); for(int i=0;i<7;i++) printf(" %a %a",b.lo[i],b.hi[i]);
    if(CS!='Q'){ BAD=false; I v[NV]; for(int i=0;i<NV;i++) v[i]=I(b.lo[i+1],b.hi[i+1]); Plan p; Arg<I> a; Out<I> o; chart(v,a,p,NAT,true); model(a.g,a.R,a.E,a.lam,a.s,a.u,a.al,a.be,a.x,a.y,a.Kf,p,NAT,true,o); bool ok1=!BAD;
      G6 V[NV]; for(int i=0;i<NV;i++){V[i].v=v[i];V[i].d[i]=I(1.0);} Arg<G6> A; Out<G6> O; Plan q=p; chart(V,A,q,ADM,false); model(A.g,A.R,A.E,A.lam,A.s,A.u,A.al,A.be,A.x,A.y,A.Kf,q,ADM,false,O); bool ok2=ok1&&!BAD;
      printf(" %d %d %d %d %d %d %a",ok1,ok2,p.c1,p.c2,p.c3,p.cK,threshold(b)); printf(" %a %a %a",p.v1,p.v2,p.v3); printf(" %a",p.vK);
      const I*z[8]={&o.Fa,&o.Fb,&o.Ga,&o.Gb,&o.Ja,&o.Jb,&o.Xa,&o.Xb}; for(auto*x:z) printf(" %a %a",x->lo,x->hi);
      const G6*g[8]={&O.Fa,&O.Ga,&O.Gb,&O.Ja,&O.Xa,&O.Xb,&O.Ca,&O.Cb}; for(auto*x:g){ printf(" %a %a",x->v.lo,x->v.hi); for(int i=0;i<NV;i++) printf(" %a %a",x->d[i].lo,x->d[i].hi); } }
    if(CS!='Q'){ for(double d:DBG) printf(" %a",d); } printf("\n"); } }
