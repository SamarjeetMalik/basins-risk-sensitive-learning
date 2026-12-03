#include "core.h"
#define main main_unused
#include "prove.cpp"
#undef main
extern "C" int box_eval(int ch,int ori,const double*l,const double*h,double*out){ chart=ch;orient=ori;MARGIN=0; B7 b; for(int i=0;i<7;i++){b.l[i]=l[i];b.h[i]=h[i];} b.dep=0; Out o{-1e300,-1e300}; int c=eval(b,o); out[0]=o.g; out[1]=o.W; return c; }
extern "C" void elem(double a,double b,double*o){ I x(a,b); I l=log(x),e=exp(x); o[0]=l.lo;o[1]=l.hi;o[2]=e.lo;o[3]=e.hi; }
extern "C" void ellb(double a,double b,double kl,double kh,double*o){ Ctx C{I(kl,kh)}; I l=C.ell(I(a,b)); o[0]=l.lo;o[1]=l.hi; }
