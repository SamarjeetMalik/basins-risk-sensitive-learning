from basinlib import *
a=(0.4601,0.1761,0.9308,0.5875,1.9022)
for p in [(0.6,0.9999),(0.9,0.9),(0.6,0.6)]:
    print(p, lim(p,a,T=1e3), lim(p,a,T=4e4))
for z in (0.3,0.5,0.6,0.9,0.99): print(z, Dz(z,a))
