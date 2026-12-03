import numpy as np, sys
b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
for nm in ('cert_m0','cert_m025'):
    z=np.load(b+f'gap_to_one/as_run/runs/{nm}_leaves.npz'); a=np.concatenate([z['lo'],z['hi'],z['code'][:,None].astype(float)],1); a.tofile(sys.argv[1]+f'/{nm}.bin'); print(nm,len(a))
