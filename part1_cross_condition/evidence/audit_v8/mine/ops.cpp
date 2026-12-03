#include "iv.h"
extern "C" void ops(double a,double b,double c,double d,double*o){ I x(a,b),y(c,d); I r[5]={x+y,x-y,x*y,x/y,sqr(x)}; for(int i=0;i<5;i++){o[2*i]=r[i].lo;o[2*i+1]=r[i].hi;} }
