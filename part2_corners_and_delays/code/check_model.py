import numpy as np
from scipy.optimize import minimize_scalar
from model import Weight, Game, R_tau
gm=Game(Weight("power",gamma=0.25),6,2,1,0.5,1.0,0.35,2.3)
print("C",gm.C_power())
zs=np.linspace(0.01,0.999,2000); R=np.array([R_tau(gm,z) for z in zs])
i=R.argmax(); res=minimize_scalar(lambda z:-R_tau(gm,z),bounds=(zs[i-5],zs[i+5]),method="bounded")
zb=res.x; Rb=-res.fun; print("zbar",zb,"supR",Rb,"R(1-)",R_tau(gm,0.999999),"R(0+)",R_tau(gm,1e-6))
h=1e-4; R2=(R_tau(gm,zb+h)-2*Rb+R_tau(gm,zb-h))/h**2
g=0.25;rho=0.5;S=1
kap=np.pi/(S*zb*(1-zb)**2*g*rho**g*zb**(2*g)*np.sqrt(abs(R2)/2)); print("R''",R2,"kappa*",kap)
