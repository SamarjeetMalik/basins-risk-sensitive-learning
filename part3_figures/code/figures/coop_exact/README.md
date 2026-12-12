# Lemma 5.3 (exact cooperativity condition)
Scripts from a fresh-context AI audit, 11 Dec 2026.
- num.py: formula checks and a 4,000-set optimiser test of the lemma.
- num2.py: differential-evolution test where h(rho)<=0.
- cert.py: mpmath.iv certificates that X >= X(1,1) on (0,1]^2 for 9 parameter sets; cert_check.py: two control sets that must fail.
- dcheck.py: derivative formula vs finite differences.
Run from this folder: python num.py; python cert.py
