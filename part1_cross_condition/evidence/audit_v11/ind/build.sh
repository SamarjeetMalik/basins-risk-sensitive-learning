#!/bin/bash
# usage: build.sh SOURCE.cpp OUTPUT   (run inside audit_v11/ind)
cd "$(dirname "$0")" || exit 1
clang++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -pthread "$1" -o "$2"
