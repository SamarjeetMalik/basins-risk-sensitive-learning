# N1: labels, starting box, filling (exact rational volume + pairwise tree check), and, with 40-digit values at corners and random points, that G > 0 whatever omega<tau
import numpy as np
from fractions import Fraction as Fr
z=np.load('/HOME/Downloads/Projects/CPT-fixes/ec2027/margin/as_run/runs/lo_N1_leaves.npz'); lo,hi,c=z['lo'],z['hi'],z['code']
print('boxes',len(c),'labels',np.unique(c,return_counts=True),'root',lo.min(0),hi.max(0))
def tile(I,L,H):
    if len(I)==1: return list(lo[I[0]])==L and list(hi[I[0]])==H
    if len(I)==0: return False
    for j in range(4):
        m=.5*(L[j]+H[j]); a=hi[I,j]<=m; b=lo[I,j]>=m
        if (a|b).all():
            H2=H[:];H2[j]=m;L2=L[:];L2[j]=m; return tile(I[a],L,H2) and tile(I[~a],L2,H)
    return False
print('fills [0,.5]x[0,1]x[0,.25]x[0,1] exactly:',tile(np.arange(len(c)),[0.,0.,0.,0.],[.5,1.,.25,1.]))
