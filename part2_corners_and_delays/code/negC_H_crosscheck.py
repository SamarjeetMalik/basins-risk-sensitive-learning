"""Cross-checks for negC_H_interval.py: interval point values vs the independent float model,
and controls that are definitely false (must fail)."""
import numpy as np
from mpmath import iv, mpf
import negC_H_interval as N
from model import Weight, Game
gam,rho,eta,tau,C=0.5,0.6,0.3,0.1,-0.2
gm=Game(Weight("power",gamma=gam),2,1,1,rho,eta,tau,(1-C)/((1-rho)/rho)**gam)
pts=[(0.01,0.9),(0.02,0.24),(0.3,0.7),(0.9,0.05),(0.0253,0.9999),(0.5,0.5)]
for x,y in pts:
    gi=N.g(iv.mpf(x),iv.mpf(y)); Xi=N.X(iv.mpf(x),iv.mpf(y))
    print(f"({x},{y}) g: iv[{float(gi.a):.10f},{float(gi.b):.10f}] float {gm.g(x,y):.10f} | X: iv[{float(Xi.a):.8f},{float(Xi.b):.8f}] float {gm.X(x,y):.8f}")
print("float X(1.5e-4,0.305)=",gm.X(1.5e-4,0.305))
print("ctrl1 X>0 on [1e-4,2e-4]x[0.3,0.31] (must be False):",N.certify(N.X,((mpf('1e-4'),mpf('2e-4')),(mpf('0.3'),mpf('0.31'))),+1,maxdepth=20)[0])
print("ctrl2 g<0 on [0.03,0.04]x[0.99,1] (must be False):",N.certify(N.g,((mpf('0.03'),mpf('0.04')),(mpf('0.99'),mpf(1))),-1,maxdepth=20)[0])
print("ctrl3 g(z,z)<0 on [0.8,0.9] (must be False, D zero at 0.828):",N.certify(lambda z:N.g(z,z),((mpf('0.8'),mpf('0.9')),None),-1,maxdepth=20)[0])
w=N.X(iv.mpf([0.02,1]),iv.mpf([0.35,1])); print("one-box enclosure of X on [0.02,1]x[0.35,1]:",w)
w=N.g(iv.mpf([0.02,0.4]),iv.mpf([0.02,0.4])); print("enclosure of g(z,z) if z treated independently:",w)
w=N.g(iv.mpf([0.02,0.4]),iv.mpf([0.02,0.4])); 
