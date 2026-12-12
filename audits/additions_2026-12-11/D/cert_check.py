from cert import run
from num import Xmine, h
# negative controls: h(rho)>0 -> corner typically not min; certification must fail
for p in [(0.5,0.4,1,0.0,1.0),(0.5,0.6,1,0.5,0.0),(0.3,0.3,0.9,0.5,0.2)]:
    ok,nb,X11,fail=run(*p,maxdepth=14)
    print('control',p,'h(rho)=',h(p[1],p[0],p[1],p[2],p[3]),'certified',ok,'boxes',nb,'fail box',fail)
