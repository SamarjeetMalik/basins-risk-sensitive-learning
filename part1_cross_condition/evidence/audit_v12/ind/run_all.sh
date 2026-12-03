#!/bin/bash
# usage: bash run_all.sh OUTDIR THREADS MARGIN   (builds, runs every part of the independent proof, keeps all outputs)
set -e
cd "$(dirname "$0")"
O=$1; T=$2; M=$3; mkdir "$O"
{ clang++ --version | head -1; sw_vers -productVersion; uname -m; date; shasum -a 256 iv.hpp tables.hpp model.hpp cross.cpp small.cpp build.sh gen_tables.py; } > "$O/versions.txt"
bash build.sh small.cpp "$O/small"; bash build.sh cross.cpp "$O/cross"
"$O/small" W > "$O/W.out"; "$O/small" V 22 1 > "$O/V22.out"; "$O/small" V 6 0.125 > "$O/V6.out"; "$O/small" U 22 r > "$O/U.out"
for c in R1 R2 P1 P2 Q1 Q2 B1 B2 C1 C2; do "$O/cross" $c $T $M > "$O/$c.out"; done
date >> "$O/versions.txt"
grep -h -A0 VERDICT "$O"/*.out | sort | uniq -c
