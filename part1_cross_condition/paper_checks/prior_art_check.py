"""Tests conditions of the theorem reprinted as Jiang-Shi (2008), Theorem 3.1, on this paper's examples (see PRIOR_ART_UPDATE.md).
Numerical only.  r is the spectral radius of exp(J): J is the logit Jacobian (S = 1) at an equilibrium, by central differences.
Run: python -I -B prior_art_check.py"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, figures_basins as F
from scipy.linalg import expm
def jac(M,z,h=1e-5):
    t=F.lg(z); f=lambda a,b:np.array(M.F([a,b])); return np.c_[(f(t+h,t)-f(t-h,t))/(2*h),(f(t,t+h)-f(t,t-h))/(2*h)]
def row(n,M,zs):
    for z in zs:
        J=jac(M,z); E=expm(J); print(n,'z=%.5f'%z,'eig',np.sort(np.linalg.eigvals(J).real),'r-1 = %.3e'%(max(abs(np.linalg.eigvals(E)))-1),'DPhi strongly positive:',bool((E>0).all()))
P=lambda t,C=.4:F.Model('power',.25,.5,1.,t,C=C)
for t in (.2995,.35): M=P(t); row('sharing tau=%s'%t,M,F.zeros(M)); print('   D near 1 positive:',M.D(1-1e-7)>0)
s,C=F.touch_values(); M=P(.35,C); row('touch',M,[s])
M=F.Model('power',.005,.25,1.,.5,C=.4659); row('Ex 5.3',M,F.zeros(M)); print('   X at (.172,.167):',M.X(.172,.167))
# Jacobian of the logit field at (.172,.167).  A negative off-diagonal entry means the flow does not preserve the standard order everywhere.
h=1e-4
def J2(a,b):
    f=lambda u,v:np.array(M.F([u,v])); a,b=F.lg(a),F.lg(b); return np.c_[(f(a+h,b)-f(a-h,b))/(2*h),(f(a,b+h)-f(a,b-h))/(2*h)]
print('   field Jacobian at (.172,.167):',J2(.172,.167).tolist())
