#!/bin/bash
# usage: run_all.sh THREADS OUTDIR   Builds prove.cpp and runs all 24 cases; every line "VERDICT ...: PROVED" is needed.
cd "$(dirname "$0")" || exit 1
mkdir -p "$2"; bash build.sh prove.cpp "$2/prove" || exit 1
clang++ --version | head -1 > "$2/versions.txt"; uname -a >> "$2/versions.txt"; shasum -a 256 iv.hpp eval.hpp prove.cpp build.sh >> "$2/versions.txt"
for c in K1 K2 M8 MM S0 S R R2 P P2 Q Q2 C C2 J J2 A A2 B B2 E E2 H H2; do "$2/prove" $c $1 1 100000 > "$2/$c.out"; done
cat "$2"/*.out > "$2/ALL.txt"; grep -c ': PROVED' "$2/ALL.txt"; grep 'NOT PROVED' "$2/ALL.txt"
