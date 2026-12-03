#!/bin/bash
cd "$(dirname "$0")"
for c in "R1 8 0.23346 3e7" "R2 8 0.23346 3e7" "R1 8 0.2336 3e7" "B1 8 0.247 6e7" "B2 8 0.247 6e7" "P1 8 0.42 1e8" "P2 8 0.42 1e8" "Q1 8 0.60 3e7" "Q2 8 0.60 3e7" "C1 8 0.45 3e7"; do echo "== cross $c"; out1/cross $c; done
for m in a b one; do echo "== small U 22 $m"; out1/small U 22 $m 3e8 | grep -v "open dep"; done
