#include "iv.hpp"
#include <cstdio>
#include <cstdint>
#include <cstring>
static uint64_t S; static uint64_t nx() { S ^= S << 13; S ^= S >> 7; S ^= S << 17; return S; } static double U01() { return (nx() >> 11)*0x1p-53; }
int main(int c, char** v) { S = 0x9E3779B97F4A7C15ull*(1 + atoll(v[1])); int n = atoi(v[2]);
  for (int i = 0; i < n; i++) { int m = i % 6; double x;
    if (m == 0) x = (U01() - .5)*1300; else if (m == 1) x = (U01() - .5)*2; else if (m == 2) x = std::ldexp(U01() - .5, -(int)(U01()*60)); else if (m == 3) x = std::round((U01()-.5)*1800)*0.6931471805599453; else if (m == 4) x = (U01()-.5)*40; else x = 0;
    printf("E %a %a %a\n", x, ex(x, false), ex(x, true));
    double y; if (m == 0) y = std::exp((U01() - .5)*1300); else if (m == 1) y = 1 + (U01() - .5)*0x1p-30; else if (m == 2) y = 1 + (U01()-.5)*.1; else if (m == 3) y = std::ldexp(1.0, (int)((U01()-.5)*1800)); else if (m == 4) y = U01(); else y = U01()*10;
    printf("L %a %a %a\n", y, lg(y, false), lg(y, true));
    I a(U01() - .5, 0), b(U01()-.3, 0); a.h = a.l + U01(); b.h = b.l + U01()*.5; double ta = a.l + (a.h - a.l)*U01(), tb = b.l + (b.h - b.l)*U01(); ta = std::min(ta, a.h); tb = std::min(tb, b.h);
    I s_ = a + b, d_ = a - b, p_ = a*b, q_ = a/b, r_ = sq(a); printf("A %a %a %a %a %a %a %a %a %a %a %a %a\n", ta, tb, s_.l, s_.h, d_.l, d_.h, p_.l, p_.h, q_.l, q_.h, r_.l, r_.h);
    I X(std::ldexp(U01(), -(int)(U01()*30)), 0); X.h = X.l*(1 + U01()); I K(-1 - U01(), 0); K.h = K.l + U01()*.2; double tx = std::min(X.l + (X.h - X.l)*U01(), X.h), tk = std::min(K.l + (K.h - K.l)*U01(), K.h); I w = pw(X, K);
    printf("P %a %a %a %a\n", tx, tk, w.l, w.h); } }
