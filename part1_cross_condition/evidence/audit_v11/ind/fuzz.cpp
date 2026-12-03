// Prints random boxes of every case of prove.cpp, each with a point in it and the code and bounds of ev(), for fuzz.py to compare with 50-digit values.
#define NOMAIN
#include "prove.cpp"
#include <cstdint>
static uint64_t S; static double U01() { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return (S >> 11)*0x1p-53; }
int main(int c, char** v) { S = 0x9E3779B97F4A7C15ull*(2*atoll(v[1]) + 1); int n = atoi(v[2]); const char* C[] = {"K1","K2","M8","MM","S0","S","R","R2","P","P2","Q","Q2","C","C2","J","J2","A","A2","B","B2","E","E2","H","H2"};
  for (const char* cs : C) { std::vector<std::pair<double,double>> R; setup(cs, R);
    for (int i = 0; i < n; i++) { double L[7], H[7], P[7]; double sc = std::pow(10.0, -6*U01());
      for (int j = 0; j < DIM; j++) { double a = R[j].first, b = R[j].second, w = b - a, q = U01(), x = U01() < .3 ? a + w*std::pow(10.0, -6*U01()) : a + w*U01(); if (q < .05) x = a; if (q > .95) x = b; double ww = w*sc*U01(), t = U01() < .25 ? std::round(U01()) : U01();
        x = std::min(std::max(x, a), b); L[j] = std::max(a, x - t*ww); H[j] = std::min(b, x + (1-t)*ww); P[j] = x; if (!(L[j] < H[j])) { L[j] = std::max(a, L[j] - w*1e-9); H[j] = std::min(b, H[j] + w*1e-9); } }
      Res r = ev(L, H); printf("%s %d %a %a", cs, r.code, r.ns, r.xm); for (int j = 0; j < DIM; j++) printf(" %a", P[j]); printf("\n"); } } }
