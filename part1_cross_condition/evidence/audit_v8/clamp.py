import numpy as np
b='/HOME/Downloads/Projects/CPT-fixes/ec2027/'
for nm in ('cert_m0','cert_m025'):
    z=np.load(b+f'gap_to_one/as_run/runs/{nm}_leaves.npz'); lo,hi,c=z['lo'],z['hi'],z['code']
    k,t,e,om,u,ep,v,p=range(8); r=c!=5
    print(nm,'non-empty-label boxes:',int(r.sum()))
    print('  inf om = 0 (b_om clamp active, b_ku must supply the bound):',int((r&(lo[:,om]==0)).sum()),' inf u = 0 (b_ku clamp active):',int((r&(lo[:,u]==0)).sum()),' both (Bup invalid for points near 0):',int((r&(lo[:,om]==0)&(lo[:,u]==0)).sum()))
    print('  inf p = 0 and inf u = 0, label 4 (ln B/Zbar clamp active):',int(((c==4)&(lo[:,p]==0)&(lo[:,u]==0)).sum()))
    print('  p=1 edge, label 4:',int(((c==4)&(hi[:,p]==1)).sum()),' kappa.lo=0 label 4:',int(((c==4)&(lo[:,k]==0)).sum()),'smallest width ratio',float(((hi-lo)/np.array([.051,.5,1,4,4,4,1,1])).min()))
    print('  label-5 boxes by reason: om,u<=1/4:',int(((c==5)&(hi[:,om]<=.25)&(hi[:,u]<=.25)).sum()),' z>=4:',int(((c==5)&((lo[:,om]+lo[:,u]+lo[:,ep])>=4)).sum()))
