// Independent interval proof that g > 0 for 0<kappa<=0.051, 0<=tau<=1/2, 0<eta<=1, 0<om<=1/4, 0<=u<=1/4 (Lemma nearK; s=1 included).
// Divide: tau part  A^{1+k} g_a >= 2 s M1^2 - A (s c1 + eta(1-2k) M1) - Y (s c3 + eta (1-2k) k um+),   Y = A (A/B)^k,
//   (2k^2 um^2 B^{-1-k} >= 0 dropped).  Y <= A (A/Blo)^k when Blo>0, and always Y <= A^{1-k} (A^2/B)^k <= A^{1-k} (9.2/k)^k:
//   with m=max(om,u)<=1/4: A <= (1+2+k/4)m < 3.02 m;  B >= k m^2 if m=u;  B >= s^2 om >= 4 s^2 m^2 >= k m^2 if m=om. So A^2/B <= 9.2/k.
// (1-2tau) part: Q^{1+k} g_b = s V Q_u - Q (s c2 + eta(1-2k) V).
#include "core.h"
#include <vector>
#include <cstdio>
int main(){ struct B{double l[4],h[4];int d;}; std::vector<B> st{{{0,0,0,0},{0.051,1,.25,.25},0}}; long n=0,ok=0; double w0[4]={.051,1,.25,.25}; double ma=9,mb=9;
 while(!st.empty()){ B b=st.back(); st.pop_back(); n++; I k(b.l[0],b.h[0]),e(b.l[1],b.h[1]),o(b.l[2],b.h[2]),u(b.l[3],b.h[3]); I one(1),two(2);
  I s=one-k*e*u, sg=k*e*o*s, rho=k*e*e*o, c1=one+rho-two*e,c2=one+rho-e,c3=one+rho;
  I A=o*sqr(s)+two*s*u+k*sqr(u), Bq=o*sqr(s)+k*sqr(u), Q=o*sqr(s)+s*u+k*sqr(u); A.lo=std::max(A.lo,0.0);Q.lo=std::max(Q.lo,0.0);
  I M1=s-sg+k*(one-e)*u, V=s-sg+k*u, Qu=s-two*sg+k*(two-e)*u, um=pos(u-e*o*s);
  auto xk=[&](double kh)->I{ return I(1); }; (void)xk;
  I Ah(A.hi), kh(b.h[0]), kl(b.l[0]);
  // A^{1-k}: A<1 => <= A^{1-kh};  (9.2/k)^k increases in k for k<9.2/e
  double Y=(exp((one-kh)*log(Ah))*exp(kh*log(I(9.2)/kh))).hi;
  if(Bq.lo>0){ double y2=(Ah*exp(kh*log(I(std::max(1.0,(Ah/I(Bq.lo)).hi))))).hi; Y=std::min(Y,y2);} 
  I ga=two*s*sqr(M1)-A*(s*c1+e*(one-two*k)*M1)-I(Y)*(s*c3+e*(one-two*k)*k*um);
  I gb=s*V*Qu-Q*(s*c2+e*(one-two*k)*V);
  if(Ah.hi<1&&ga.lo>0&&gb.lo>0){ ok++; ma=std::min(ma,ga.lo);mb=std::min(mb,gb.lo); continue;}
  if(b.d>60||n>50000000){ printf("OPEN %g %g | %g %g | %g %g | %g %g  ga %g gb %g Y %g\n",b.l[0],b.h[0],b.l[1],b.h[1],b.l[2],b.h[2],b.l[3],b.h[3],ga.lo,gb.lo,Y); return 1; }
  int j=0; double ww=-1; for(int i=0;i<4;i++){double w=(b.h[i]-b.l[i])/w0[i]; if(w>ww){ww=w;j=i;}} double m=.5*(b.l[j]+b.h[j]); B x=b,y=b; x.h[j]=m;y.l[j]=m;x.d++;y.d++; st.push_back(x);st.push_back(y);} 
 printf("nearK PROVED: %ld boxes, %ld evaluations; smallest certified A^{1+k}g_a %.5f, Q^{1+k}g_b %.5f\n",ok,n,ma,mb); }
