// prints "code lo hi ..." for random boxes of small.cpp's cases; fuzz_small.py checks each code's meaning at points of the box
#define main main_small
#include "small.cpp"
#undef main
#include <random>
int main(int argc,char**argv){ CS=argv[1][0]; int N=atoi(argv[2]); std::mt19937_64 R(atoi(argv[3])); auto U=[&]{return std::uniform_real_distribution<double>(0,1)(R);}; int n; Box b0;
  if(CS=='W'){ n=3; b0={{0,0,0},{0.5,1.07,1},0}; } else if(CS=='V'){ n=4; b0={{0,0,0,0},{G1,E0,1,up(1.0/22)},0}; } else { n=5; MUL="r"; b0={{0,0,0,0,0},{G1,0.5,E0,1,22},0}; }
  for(int it=0;it<N;it++){ Box b=b0; double sc=std::pow(10.0,-0.3-3*U()); for(int i=0;i<n;i++){ double H=b0.hi[i]-b0.lo[i],w=H*sc*U(),c=U(); if(CS=='U'&&i==4){ w*=0.1; c=c*c; } if(U()<.1)c=0; else if(U()<.1)c=1; b.lo[i]=b0.lo[i]+c*(H-w); b.hi[i]=std::min(b0.hi[i],b.lo[i]+w); }
    printf("%d",ev(b)); for(int i=0;i<n;i++) printf(" %a %a",b.lo[i],b.hi[i]); printf("\n"); } }
