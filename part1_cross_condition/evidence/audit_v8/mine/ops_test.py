import ctypes, numpy as np
from fractions import Fraction as F
L=ctypes.CDLL('/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v8/mine/libops.dylib'); D=ctypes.c_double; L.ops.argtypes=[D]*4+[ctypes.POINTER(D)]; o=(D*10)()
r=np.random.default_rng(0); bad=0; n=0
for i in range(60000):
    v=[float(r.normal()*10**r.uniform(-30,30)*r.choice([0,1,1,1])) for _ in range(4)]; a,b=sorted(v[:2]); c,d=sorted(v[2:]); L.ops(a,b,c,d,o)
    for x in (a,b):
        for y in (c,d):
            X,Y=F(x),F(y); t=[X+Y,X-Y,X*Y,X/Y if (c>0 or d<0) else None,X*X]
            for j in range(5):
                if t[j] is None: continue
                n+=1; l,h=o[2*j],o[2*j+1]; bad+= not((l==float('-inf') or F(l)<=t[j]) and (h==float('inf') or t[j]<=F(h)))
print('interval +,-,*,/,sqr at endpoints against exact rationals:',n,'checks, violations',bad)
