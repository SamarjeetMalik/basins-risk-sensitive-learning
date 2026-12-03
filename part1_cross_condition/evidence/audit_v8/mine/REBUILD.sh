# rebuild and rerun the independent proof (about 10 min on 4 cores)
cd /HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine
F="-O2 -ffp-contract=off -fno-fast-math -std=c++17"
clang++ $F prove.cpp -o prove; clang++ $F nearK.cpp -o nearK; ./nearK
for m in 0 0.25 0.5; do for c in 1 2; do for o in 0 1; do ./prove $c $o $m 0 1 1000000000 & done; done; wait; done
