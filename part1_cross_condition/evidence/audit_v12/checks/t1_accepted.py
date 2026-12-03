# T1 boxes labelled 2 on which omega s^2 + (1-s)^2/eta^2 < 1/16 everywhere, in exact rational arithmetic: the maximum over the box is at omega = max, eta = min and
# (convex in s) one end of the s-interval.  Such boxes need no check, so relabelling them 5 is correct.  Repeats the two random draws of controls_labels.py up to T1.
import numpy as np
from fractions import Fraction as F
W='/HOME/Downloads/Projects/CPT-fixes/ec2027/sharp/as_run/runs/'
z=np.load(W+'sh_T1_leaves.npz'); lo,hi,c=z['lo'],z['hi'],z['code']
ok=[]
for i in np.where(c==2)[0]:
    if max(hi[i,3]*s*s+(1-s)**2/lo[i,2]**2 for s in(lo[i,4],hi[i,4]))<0.0626:
        if max(F(hi[i,3])*F(s)**2+(1-F(s))**2/F(lo[i,2])**2 for s in(lo[i,4],hi[i,4]))<F(1,16): ok.append(i)
print('T1 boxes with label 2 that are entirely outside the region (exact):',len(ok),'of',(c==2).sum(),'; expected in a random 300: %.2f'%(300*len(ok)/(c==2).sum()))
