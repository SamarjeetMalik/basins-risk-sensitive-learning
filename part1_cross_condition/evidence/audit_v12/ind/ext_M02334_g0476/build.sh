#!/bin/bash
# usage: bash build.sh file.cpp out
set -e
cd "$(dirname "$0")"
clang++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -pthread "$1" -o "$2"
