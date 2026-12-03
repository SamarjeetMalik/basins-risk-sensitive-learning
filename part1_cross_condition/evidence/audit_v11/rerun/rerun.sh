#!/bin/bash
# reruns frozen runs into audit_v11/rerun/out (4 at once); arguments identical to sweep.py
PY=<scratch>/auditP/venv/bin/python
M=/HOME/Downloads/Projects/CPT-fixes/ec2027/margin; O=/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v11/rerun/out; mkdir -p $O
run() { $PY -I -B "$@" --maxboxes 600000000 --save > /dev/null; }
hi() { run $M/as_run/margin/verify_hi.py $1 $2 $O ${3:+--g $3 $4}; }
lo() { run $M/as_run/margin/verify_lo.py $1 $2 $O --margin 0.03125 ${3:+--g $3 $4}; }
co() { run $M/as_run_co/margin/verify_co.py $1 co_$1 $O --margin 0.03125; }
( for c in R P1 P2 Q1 Q2 S1 S2 T1 T2; do co $c; done; hi K hi_K; lo N1 lo_N1; lo N5 lo_N5; lo N2 lo_N2; lo N3 lo_N3 ) &
( hi B1 hi_B1_10 0.935 0.95; hi C1 hi_C1 ) &
( lo A3 lo_A3_4 0.08 0.12; lo B1 lo_B1_0 0.12 0.15; hi B2 hi_B2_07 0.85 0.9) &
wait
