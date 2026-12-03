#include "iv.hpp"
#include <cstdio>
#include <cstdlib>
// reads "x" (hex doubles) from stdin; prints log and exp bounds
int main(){ double x; while(std::scanf("%la",&x)==1){ BAD=false; I L=x>0?log(I(x)):I(0); bool b1=BAD; BAD=false; I E=exp(I(x)); bool b2=BAD; std::printf("%d %a %a %d %a %a\n",b1,L.lo,L.hi,b2,E.lo,E.hi);} }
