#!/bin/bash
cd "$(dirname "$0")"
for c in "Q1 8 0.76 1e7" "Q2 8 0.76 1e7" "P1 8 1.8 1e7" "P2 8 1.8 1e7"; do echo "== cross $c"; out1/cross $c; done
