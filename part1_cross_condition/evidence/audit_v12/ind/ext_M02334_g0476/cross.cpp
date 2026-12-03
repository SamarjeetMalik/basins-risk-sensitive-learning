// Branch and bound for the cross and for gamma in [0.47,1/2]: at every point of each region, F <= 0, or X/(S gamma) > M whenever G <= 0.
// A box is certified by: sup F <= 0; inf G > 0; inf J > 0; or inf (X - M + th*C + la*G) > 0 for one la >= 0 and th in [0,1] (C > 0 there), by natural bounds or by
// mean-value (Baumann) bounds.  tau enters affinely, so every bound is taken at both ends of the tau interval with the same la and th.
// Usage: cross CASE [threads] [M] [maxboxes] [--sub i lo hi ...]
#include "model.hpp"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <thread>
#include <mutex>
#include <atomic>
#include <condition_variable>
#include <chrono>
static double M0=0.23;
inline thread_local double DBG[6];              // last mean-value bound: used, th, la, 2 (G) or 3 (J), the bounds at the two tau ends.  Only for fuzz.cpp
static const double A0=8.0, R2=7.0, UF=2.3;
struct Box{ double lo[7],hi[7]; int dep; };      // coordinate 0 is tau, 1..6 are the AD variables (Q: 7 plain coordinates)
static char CS; static bool V2;                   // chart letter and version
// chart: fills the model arguments from the six variables.  Kf: the C factor; pK: its constant lower bound if it is not smooth on the box.
template<class T> struct Arg{ T g,R,E,lam,s,u,al,be,x,y,Kf; };
template<class T> static void chart(const T*v,Arg<T>&a,Plan&p,Mode m,bool mk){
  const T&g=a.g; a.g=v[0]; T k=1.0-g; T low,high,bl,bh;
  auto cl=[&](T&t){ if(m!=PT) val(t)=clampI(val(t),0.0,1.0); };      // only tightens: these quantities are in [0,1] at every point used
  if(CS=='R'){ a.R=v[1]; a.E=v[2]; a.lam=T(1.0); a.s=v[3]; T d=1.0-a.s; cl(d); a.u=d; low=a.s*v[4]; bl=d+a.s*(1.0-v[4]); bh=d*(1.0-v[5]); cl(bl); cl(bh); high=1.0-bh; cl(high); cl(low); }
  else if(CS=='B'){ a.E=v[2]; a.R=v[1]*(a.E*a.E); a.lam=T(1.0); a.s=v[3]; T d=1.0-a.s; cl(d); a.u=d; low=a.s*v[4]; bl=d+a.s*(1.0-v[4]); high=v[5]; bh=1.0-high; cl(bl); cl(bh); cl(low); }
  else if(CS=='P'){ a.R=T(1.0); a.E=v[1]; a.lam=v[2]; T one(1.0); a.s=one/(1.0+a.lam*v[3]); a.u=v[3]*a.s; cl(a.s); bl=a.u+(T(A0)-a.u)*v[4]; bh=a.u*v[5]; low=1.0-a.lam*bl; high=1.0-a.lam*bh; cl(low); cl(high); }
  else { /*C*/ a.R=v[1]; a.E=T(1.0); a.lam=v[2]; a.u=v[3]; a.s=1.0-a.lam*a.u; cl(a.s); bl=a.u+(T(UF)-a.u)*v[4]; bh=UF*v[5]; low=1.0-a.lam*bl; high=1.0-a.lam*bh; cl(low); cl(high); }
  I s=val(a.s), gi=val(g), ki=1.0-gi;
  if(CS=='R'||CS=='B'){                       // K = s^-g (w high)^-k, decreasing in s, w, high
    T wh=v[4]*high; I W=val(wh);
    if(mk){ p.cK = !(W.lo>0.4*W.hi) || !(s.lo>0.4*s.hi) || !(W.lo>1e-20) || !(s.lo>1e-20); if(p.cK){ I S(std::min(std::max(s.hi,1e-50),1.0)), Wh(std::min(std::max(W.hi,1e-50),1.0)); p.vK=std::max(0.0,exp(-(gi*log(S))-ki*log(Wh)).lo); } }
    if(!p.cK) a.Kf=pw(a.s,0.0-g)*pw(wh,0.0-k);
  } else {                                     // K = s^(1-2g) (low high)^-k; with low <= s it is >= s^-g high^-k
    T xy=low*high; I W=val(xy), H=val(high);
    if(mk){ p.cK = !(W.lo>0.4*W.hi) || !(s.lo>0.01); if(p.cK){ I S(std::min(std::max(s.hi,1e-50),1.0)), Hh(std::min(std::max(H.hi,1e-50),1.0)); p.vK=std::max(0.0,exp(-(gi*log(S))-ki*log(Hh)).lo); } }
    if(!p.cK) a.Kf=pw(a.s,1.0-2.0*g)*pw(xy,0.0-k);
  }
  if(V2){ a.al=bh; a.be=bl; a.x=high; a.y=low; } else { a.al=bl; a.be=bh; a.x=low; a.y=high; }
}
static double threshold(const Box&b){          // upper bound of M lam^(2k)
  if(CS=='R'||CS=='B') return M0;
  int i=3; double L=std::min(b.hi[i],1.0); I t=pw(I(L),2.0*(1.0-I(b.hi[1]))); return up(M0*std::min(t.hi,1.0)); }
static bool emptyBox(const Box&b){
  if(CS=='R') return up(b.hi[2])<dn(0.1*dn(b.lo[3]*b.lo[3]))*(1-1e-12);          // rho < eta^2/10 on the whole box
  if(CS=='P') return dn(b.lo[2]*b.lo[3])>1;
  if(CS=='B'||CS=='C') return b.lo[2]>b.hi[0];                                    // omega > tau
  return false; }
static inline double lin(double t,double a,double b){ // lower bound of t*a+(1-2t)*b for lower bounds a,b; 0<=t<=1/2
  return (I(t)*I(a)+pos(1.0-2.0*I(t))*I(b)).lo; }
static const double LA[]={0.02,0.04,0.06,0.08,0.1,0.12,0.14,0.16,0.18,0.2,0.22,0.25,0.28,0.32,0.36,0.4,0.45,0.5,0.6,0.7,0.85,1.0,1.3,1.7,2.2,3,4.5,7,12,25}; static const int NL=sizeof(LA)/8; static const double TH[]={1.0,0.0,0.5,0.2,0.1,0.05,0.02,0.005,0.001,2e-4,2e-5};
struct Res{ int code; int split; };              // code 0 open, 1 F<=0, 2 G or J>0, 3 natural X, 4 centred, 5 empty
static Res evalBox(const Box&b,const double*W0){
  Res r; r.code=0; r.split=-1; BAD=false;
  if(emptyBox(b)){ r.code=5; return r; }
  I v[NV]; for(int i=0;i<NV;i++) v[i]=I(b.lo[i+1],b.hi[i+1]);
  double tl=b.lo[0], th=b.hi[0], mt=threshold(b);
  Plan p; Arg<I> a; Out<I> o; chart(v,a,p,NAT,true); model(a.g,a.R,a.E,a.lam,a.s,a.u,a.al,a.be,a.x,a.y,a.Kf,p,NAT,true,o);
  bool natOK=!BAD;
  if(natOK){
    double Fh=std::max(-lin(tl,-o.Fa.hi,-o.Fb.hi),-lin(th,-o.Fa.hi,-o.Fb.hi));
    double Fl=std::min(lin(tl,o.Fa.lo,o.Fb.lo),lin(th,o.Fa.lo,o.Fb.lo));
    double Gl=std::min(lin(tl,o.Ga.lo,o.Gb.lo),lin(th,o.Ga.lo,o.Gb.lo)), Jl=std::min(lin(tl,o.Ja.lo,o.Jb.lo),lin(th,o.Ja.lo,o.Jb.lo));
    double Xl=std::min(lin(tl,o.Xa.lo,o.Xb.lo),lin(th,o.Xa.lo,o.Xb.lo));
    double Kl=p.cK?p.vK:a.Kf.lo; double C=0; if(Fl>0&&Kl>0) C=(a.g*(a.lam*I(Kl))*I(Fl)).lo; if(!(C>0))C=0;
    if(std::isfinite(Fh)&&Fh<=0){ r.code=1; return r; }
    if((std::isfinite(Gl)&&Gl>0)||(std::isfinite(Jl)&&Jl>0)){ r.code=2; return r; }
    double X=dn(dn(Xl+C)-mt);
    if(std::isfinite(X)&&X>0){ r.code=3; return r; }
  }
  // centred forms
  BAD=false; G6 V[NV]; for(int i=0;i<NV;i++){ V[i].v=v[i]; V[i].d[i]=I(1.0); }
  if(natOK){
  Arg<G6> A; Out<G6> O; Plan q=p; chart(V,A,q,ADM,false); model(A.g,A.R,A.E,A.lam,A.s,A.u,A.al,A.be,A.x,A.y,A.Kf,q,ADM,false,O);
  if(!BAD){
    I pt[NV]; for(int i=0;i<NV;i++) pt[i]=I(0.5*(b.lo[i+1]+b.hi[i+1]));
    Arg<I> am; Out<I> om; chart(pt,am,q,PT,false); model(am.g,am.R,am.E,am.lam,am.s,am.u,am.al,am.be,am.x,am.y,am.Kf,q,PT,false,om);
    if(!BAD){
      double ts[2]={tl,th}; int nt=(tl==th)?1:2; double best=-1e300; int bi=-1,bk=0; double bth=0; 
      // combined gradients at both tau ends: X0, C, G, J
      double gl[2][4][NV],gh[2][4][NV],fm[2][4];
      for(int t=0;t<nt;t++){ I T(ts[t]), W=pos(1.0-2.0*T); const G6*pa[4]={&O.Xa,&O.Ca,&O.Ga,&O.Ja}; const G6*pb[4]={&O.Xb,&O.Cb,&O.Gb,&O.Jb}; const I*qa[4]={&om.Xa,&om.Ca,&om.Ga,&om.Ja}; const I*qb[4]={&om.Xb,&om.Cb,&om.Gb,&om.Jb};
        for(int j=0;j<4;j++){ fm[t][j]=(T*(*qa[j])+W*(*qb[j])).lo; for(int i=0;i<NV;i++){ I d=T*pa[j]->d[i]+W*pb[j]->d[i]; gl[t][j][i]=d.lo; gh[t][j][i]=d.hi; } } }
      double hw[NV]; for(int i=0;i<NV;i++) hw[i]=0.5*(b.hi[i+1]-b.lo[i+1]);
      // heuristic choice (plain floats): th in {0,1}, la from the list, with G or J; k=2 or 3
      auto score=[&](double thc,double la,int kk,double&worst){ double mn=1e300; for(int t=0;t<nt;t++){ double f=fm[t][0]+thc*fm[t][1]+la*fm[t][kk]-mt; for(int i=0;i<NV;i++){ double lo=gl[t][0][i]+(thc>0?thc*gl[t][1][i]:0)+la*gl[t][kk][i], hi=gh[t][0][i]+(thc>0?thc*gh[t][1][i]:0)+la*gh[t][kk][i];
            double w=2*hw[i]; double loss; if(lo>=0) loss=lo*hw[i]; else if(hi<=0) loss=-hi*hw[i]; else loss=std::max(0.0,-lo*hi/(hi-lo)*w) ; 
            // the centre moves from the midpoint to the Baumann centre; estimate the value by the mean gradient
            if(lo>=0||hi<=0) f-=loss; else f-=loss*1.0+0*w; } mn=std::min(mn,f);} worst=mn; return mn; };
      int kkmax=(CS=='B'||CS=='C')?4:3;
      for(double thc:TH){ double wst; double s0=score(thc,0.0,2,wst); if(s0>best){best=s0;bi=-1;bth=thc;bk=2;}
        for(int kk=2;kk<kkmax;kk++) for(int l=0;l<NL;l+=(thc<1&&thc>0?2:1)){ double sc=score(thc,LA[l],kk,wst); if(sc>best){best=sc;bi=l;bth=thc;bk=kk;} } }
      double la=bi<0?0.0:LA[bi]; DBG[0]=0; DBG[1]=bth; DBG[2]=la; DBG[3]=bk; DBG[4]=DBG[5]=-1e300;
      // rigorous bound with the chosen th, la
      double loss[7]={0,0,0,0,0,0,0}; bool ok=true; double fv[2]={0,0};
      for(int t=0;t<nt;t++){
        I T(ts[t]), W=pos(1.0-2.0*T); double c[NV]; I g[NV]; const G6&Ka=bk==2?O.Ga:O.Ja; const G6&Kb=bk==2?O.Gb:O.Jb;
        for(int i=0;i<NV;i++){ I da=O.Xa.d[i], db=O.Xb.d[i]; if(bth>0){ da=da+I(bth)*O.Ca.d[i]; db=db+I(bth)*O.Cb.d[i]; } if(la>0){ da=da+I(la)*Ka.d[i]; db=db+I(la)*Kb.d[i]; }
          g[i]=T*da+W*db; double lo=b.lo[i+1],hi=b.hi[i+1]; if(g[i].lo>=0) c[i]=lo; else if(g[i].hi<=0) c[i]=hi; else { double x=(g[i].hi*lo-g[i].lo*hi)/(g[i].hi-g[i].lo); if(!(x>=lo))x=lo; if(!(x<=hi))x=hi; c[i]=x; } }
        I pc[NV]; for(int i=0;i<NV;i++) pc[i]=I(c[i]);
        Arg<I> ac; Out<I> oc; chart(pc,ac,q,PT,false); model(ac.g,ac.R,ac.E,ac.lam,ac.s,ac.u,ac.al,ac.be,ac.x,ac.y,ac.Kf,q,PT,false,oc); if(BAD){ ok=false; break; }
        I fa=oc.Xa, fb=oc.Xb; if(bth>0){ fa=fa+I(bth)*oc.Ca; fb=fb+I(bth)*oc.Cb; } if(la>0){ fa=fa+I(la)*(bk==2?oc.Ga:oc.Ja); fb=fb+I(la)*(bk==2?oc.Gb:oc.Jb); }
        I f=T*fa+W*fb-I(mt); fv[t]=f.lo;
        for(int i=0;i<NV;i++){ I dx=I(b.lo[i+1],b.hi[i+1])-I(c[i]); if(c[i]==b.lo[i+1]) dx.lo=0; if(c[i]==b.hi[i+1]) dx.hi=0; I e=g[i]*dx; f=f+e; double w=b.hi[i+1]-b.lo[i+1]; loss[i+1]=std::max(loss[i+1],std::max(std::fabs(g[i].hi),std::fabs(g[i].lo))*w*0.2+(-e.lo)); }
        DBG[4+t]=f.lo; DBG[0]=t+1; if(!(std::isfinite(f.lo)&&f.lo>0)) ok=false;
      }
      if(ok&&!BAD){ r.code=4; return r; }
      loss[0]=nt==2?0.1*std::fabs(fv[0]-fv[1]):0;
      double bl=-1; for(int i=0;i<7;i++){ if(b.hi[i]-b.lo[i]<1e-13) continue; if(std::isfinite(loss[i])&&loss[i]>bl){ bl=loss[i]; r.split=i; } }
      // safeguard: if one relative width is much larger than the chosen one, cut that one
      double wm=0; int wi=0; for(int i=0;i<7;i++){ double w=(b.hi[i]-b.lo[i])/W0[i]; if(w>wm){wm=w;wi=i;} }
      if(r.split<0 || (b.hi[r.split]-b.lo[r.split])/W0[r.split]<wm/256 || (b.dep%4==3 && (CS=='B'||CS=='C'))) r.split=wi;
      return r;
    } } }
  double wm=-1; for(int i=0;i<7;i++){ double w=(b.hi[i]-b.lo[i])/W0[i]*(i==0?0.5:1); if(w>wm){wm=w;r.split=i;} }
  return r; }
// Q: far points, natural bounds only.  Coordinates (tau, g, e, a, h, r, c): 1-low = a, l = h a, h <= 1/8, p = l r, 1-high = l z c, z = r/(1+l r).
// Q_k = (a l) q_k:  X/(S g) >= A n^g + g B n^(-k) with n = a l, A = T1/a^2, B = T2; >= k^-k B^g A^k (weighted AM-GM); also = n^-k (h T1 + g T2).
static Res evalQ(const Box&b,const double*W0){
  Res r; r.code=0; r.split=-1; BAD=false; I tau(b.lo[0],b.hi[0]),g(b.lo[1],b.hi[1]),e(b.lo[2],b.hi[2]),a(b.lo[3],b.hi[3]),h(b.lo[4],b.hi[4]),rr(b.lo[5],b.hi[5]),c(b.lo[6],b.hi[6]);
  I l=h*a; if((e*l).lo>1){ r.code=5; return r; }
  I k=1.0-g; I s=clampI(I(1.0)/(1.0+l*rr),0,1), z=rr*s;
  double ts[2]={b.lo[0],b.hi[0]};
  // no saddle, in r units: -phi'(r)
  { I w=1.0+l*rr, er=e*rr, bb=1.0+rr*rr, q=bb+er, A=q+er, P=pos(1.0-2.0*g); I ya=pw(A,-k),yb=pw(bb,-k),yq=pw(q,-k);
    I ga=ya*(2.0*(k*(e*e-1.0)*w)/A+P*clampI(1.0-e*l,0,1))-yb*(2.0*(k*w)/bb-P); I gb=yq*(k*(rr+e-l)*(e+2.0*rr)/q-1.0);
    double G=std::min(lin(ts[0],ga.lo,gb.lo),lin(ts[1],ga.lo,gb.lo)); if(!BAD&&std::isfinite(G)&&G>0){ r.code=2; return r; } }
  BAD=false; I xl=clampI(1.0-a,0,1), dz=z*c, o=clampI(1.0-l*dz,0,1), rho=l*l, eta=e*l; I q3=h*(xl*o)+dz, big=e*o, sm=e*(h*(dz*xl)); I q2=q3+(V2?sm:big), q1=q2+(V2?big:sm);
  I c1=1.0+rho-2.0*eta, c2=1.0+rho-clampI(eta,0,1), c3=1.0+rho, e1=1.0-e*e;
  auto term=[&](I Z,I A,I B)->double{ if(A.lo>=0&&B.lo>=0) return decLow(Z,A,B,g); if(!(Z.lo>1e-30)){ return -1e100; } I y=pw(Z,-k); return std::max((y*(A/Z+B)).lo,(y*(A/Z)+y*B).lo); };
  auto comb=[&](I A1,I B1,I A2,I B2,I A3,I B3){ double ta=dn(term(q1,A1,B1)+term(q3,A3,B3)), tb=term(q2,A2,B2); return std::min(lin(ts[0],ta,tb),lin(ts[1],ta,tb)); };
  I zr(0.0); double T1=comb(k*e1,zr,k,zr,k,zr), T2=comb(zr,c1,zr,c2,zr,c3), Y=comb(h*k*e1,g*c1,h*k,g*c2,h*k,g*c3);
  double X=-1e300;
  if(!BAD&&T1>1e-50&&T2>1e-50){ I t1(T1),t2(std::min(T2,1e50)),ah(a.hi); t1=I(std::min(T1,1e50)); I L=g*log(t2)+k*(log(t1)-2.0*log(ah))-k*log(k); X=exp(L).lo; }
  if(!BAD&&Y>0){ I n(std::min(up(a.hi*l.hi),1.0)); if(n.hi<1e-50) n=I(1e-50); double K=exp(-(k*log(n))).lo; X=std::max(X,dn(Y*K)); }
  if(!BAD&&std::isfinite(X)&&X>up(M0)){ r.code=3; return r; }
  double wm=-1; for(int i=0;i<7;i++){ double w=(b.hi[i]-b.lo[i])/W0[i]*(i==0?0.5:i==6?1.3:i==5?1.5:1); if(w>wm){wm=w;r.split=i;} }
  return r; }
int main(int argc,char**argv){
  std::string cs=argv[1]; int nt=argc>2?atoi(argv[2]):4; if(argc>3) M0=atof(argv[3]); double maxb=argc>4?atof(argv[4]):1e11; CS=cs[0]; V2=cs[1]=='2';
  const double E0=3.1622776601683800, G1=0.476; Box b; b.dep=0; auto set=[&](int i,double l,double h){ b.lo[i]=l; b.hi[i]=h; };   // E0 > sqrt(10)
  set(0,0,0.5);
  if(CS=='R'){ set(1,0,G1); set(2,1.0/64,1); set(3,0,1); set(4,0,1); set(5,0,1); set(6,0,1); }       // g, rho, eta, s, w, c
  if(CS=='P'){ set(1,0,G1); set(2,0,E0); set(3,0,0.125); set(4,0,R2); set(5,0,1); set(6,0,1); }       // g, e, l, r, theta, c
  if(CS=='Q'){ set(1,0,G1); set(2,0,E0); set(3,0,1); set(4,0,0.125); set(5,0,R2); set(6,0,1); }       // g, e, a, h, r, c
  if(CS=='B'){ set(0,0.1,0.5); set(1,G1,0.5); set(2,0.1,0.5); set(3,0.25,1); set(4,0,1); set(5,0,1); set(6,0,1); }   // g, omega, eta, s, w, high
  if(CS=='C'){ set(0,0.1,0.5); set(1,G1,0.5); set(2,0.1,0.5); set(3,0,0.25); set(4,0,UF); set(5,0,1); set(6,0,1); }  // g, omega, eta, u, w, c
  for(int i=5;i+2<argc;i+=3) set(atoi(argv[i]),atof(argv[i+1]),atof(argv[i+2]));
  double W0[7]; for(int i=0;i<7;i++) W0[i]=b.hi[i]>b.lo[i]?b.hi[i]-b.lo[i]:1;
  std::printf("case %s M %.17g box",cs.c_str(),M0); for(int i=0;i<7;i++) std::printf(" [%.17g,%.17g]",b.lo[i],b.hi[i]); std::printf("\n"); std::fflush(stdout);
  auto t0=std::chrono::steady_clock::now();
  std::vector<Box> st{b}; std::mutex mu; std::condition_variable cv; int busy=0; bool stop=false; long long tot[6]={0,0,0,0,0,0}, nev=0, open=0; int dmax=0; double hull[7][2]; for(auto&h:hull){h[0]=1e9;h[1]=-1e9;}
  auto work=[&]{ std::vector<Box> loc; while(true){ { std::unique_lock<std::mutex> lk(mu); while(st.empty()&&busy>0&&!stop) cv.wait(lk); if(stop||(st.empty()&&busy==0)){ cv.notify_all(); return; } int n=std::min<int>(st.size(),st.size()>200?64:1); for(int i=0;i<n;i++){ loc.push_back(st.back()); st.pop_back(); } busy++; }
      long long c[6]={0,0,0,0,0,0},ne=0,op=0; int dm=0; std::vector<Box> bad; int budget=4096;
      while(!loc.empty()&&budget-->0){ Box x=loc.back(); loc.pop_back(); Res r=CS=='Q'?evalQ(x,W0):evalBox(x,W0); ne++; dm=std::max(dm,x.dep); if(r.code){ c[r.code]++; continue; }
        int j=r.split; double m=0.5*(x.lo[j]+x.hi[j]); if(x.dep>=200||!(m>x.lo[j]&&m<x.hi[j])){ op++; bad.push_back(x); continue; }
        Box y=x; x.dep++; y.dep++; x.hi[j]=m; y.lo[j]=m; loc.push_back(x); loc.push_back(y); }
      { std::lock_guard<std::mutex> lk(mu); for(auto&q:loc) st.push_back(q); loc.clear(); for(int i=0;i<6;i++) tot[i]+=c[i]; nev+=ne; open+=op; dmax=std::max(dmax,dm); for(auto&q:bad) for(int i=0;i<7;i++){ hull[i][0]=std::min(hull[i][0],q.lo[i]); hull[i][1]=std::max(hull[i][1],q.hi[i]); } busy--; if(nev>maxb) stop=true; cv.notify_all(); } } };
  std::vector<std::thread> th; for(int i=0;i<nt;i++) th.emplace_back(work); for(auto&t:th) t.join();
  if(stop){ std::sort(st.begin(),st.end(),[](const Box&a,const Box&b){return a.dep>b.dep;}); for(size_t q=0;q<st.size()&&q<60;q+=6){ std::printf("open dep %d:",st[q].dep); for(int i=0;i<7;i++) std::printf(" [%.7g,%.7g]",st[q].lo[i],st[q].hi[i]); std::printf("\n"); }
    for(auto&q:st){ open++; for(int i=0;i<7;i++){ hull[i][0]=std::min(hull[i][0],q.lo[i]); hull[i][1]=std::max(hull[i][1],q.hi[i]); } } }
  double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
  std::printf("boxes evaluated %lld certified %lld (F<=0 %lld, G or J>0 %lld, X natural %lld, centred %lld, empty %lld) depth %d open %lld sec %.1f\n",nev,tot[1]+tot[2]+tot[3]+tot[4]+tot[5],tot[1],tot[2],tot[3],tot[4],tot[5],dmax,open,sec);
  if(open){ std::printf("open hull"); for(int i=0;i<7;i++) std::printf(" [%.5g,%.5g]",hull[i][0],hull[i][1]); std::printf("\n"); }
  std::printf("VERDICT %s\n",open?"NOT CERTIFIED":"CERTIFIED"); }
