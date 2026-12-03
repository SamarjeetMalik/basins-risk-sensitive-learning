cd /HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine
for m in 0.5; do for c in 1 2; do for o in 0 1; do ./prove $c $o $m 0 1 1000000000 > proof_m${m}_c${c}_o${o}.out & done; done; wait; done
echo done > more.done
