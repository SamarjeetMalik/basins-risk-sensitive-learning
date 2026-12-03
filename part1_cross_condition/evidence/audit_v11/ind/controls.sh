#!/bin/bash
# Negative controls: margins just below the smallest value found should be proved, larger ones must not be (budget = 4th argument, in millions of evaluations).
cd "$(dirname "$0")" || exit 1
echo "P (smallest value 0.3702): margin 0.36, then 0.375"; out2/prove P 2 11.52 100; out2/prove P 2 12 20
echo "R (D = 1.34): margin 0.07, then 0.10";               out2/prove R 2 2.24 200; out2/prove R 2 3.2 40
echo "C: margin 0.05, then 1.6";                          out2/prove C 2 1.6 30;  out2/prove C 2 51.2 10
