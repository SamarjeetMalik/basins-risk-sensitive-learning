#!/bin/bash
set -e
F="-O2 -ffp-contract=off -fno-fast-math -std=c++17"
clang++ $F prove.cpp -o prove; clang++ $F nearK.cpp -o nearK
shasum -a 256 *.cpp *.h > SHA256SUMS
./nearK > nearK.out
for c in 1 2; do for o in 0 1; do ./prove $c $o 0.5 0 1 1000000000 > c${c}_o${o}.out & done; done
wait
cat nearK.out c1_o0.out c1_o1.out c2_o0.out c2_o1.out
