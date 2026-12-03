#define main main2
#include "certre.cpp"
#undef main
extern "C" int cert_eval(const double*l,const double*h,int want,double mar,double*out){ MARGIN=mar; B8 b; for(int i=0;i<8;i++){b.l[i]=l[i];b.h[i]=h[i];} Out o{-1e300,-1e300}; int c=evalc(b,want,o); out[0]=o.g;out[1]=o.W; return c; }
