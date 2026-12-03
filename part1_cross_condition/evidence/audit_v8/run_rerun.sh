cd /HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8
PY=<scratch>/auditP/venv/bin/python
$PY -I -B ../gap_to_one/as_run/gap_to_one/verify_gap.py cert_m0 rerun --save
$PY -I -B ../gap_to_one/as_run/gap_to_one/verify_gap.py cert_m025 rerun --margin 0.25 --save
$PY -I -B ../gap_to_one/as_run/gap_to_one/check_cert.py ../gap_to_one/as_run/runs/cert_m0_leaves.npz 0.0 3 > rerun/check_m0.out 2>&1
$PY -I -B ../gap_to_one/as_run/gap_to_one/check_cert.py ../gap_to_one/as_run/runs/cert_m025_leaves.npz 0.25 3 > rerun/check_m025.out 2>&1
echo DONE
