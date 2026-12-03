# give ALL T1 boxes with label 2 the label 5: the number accepted must be exactly the number that are outside the region in exact arithmetic (checks/t1_accepted.py: 491)
import numpy as np, subprocess, struct, relabel as K
z=np.load(K.W+'sh_T1_leaves.npz'); m=z['code']==2; lo,hi=z['lo'][m],z['hi'][m]
a=['./relabel','T1','0.23','8','0','1','0']+[float(x).hex() for q in K.R['sh_T1'] for x in q]
print(subprocess.run(a,input=struct.pack('<qq',*lo.shape)+lo.tobytes()+hi.tobytes()+np.full(len(lo),5,np.int8).tobytes(),capture_output=True).stdout.decode().strip().split('\n')[-1])
