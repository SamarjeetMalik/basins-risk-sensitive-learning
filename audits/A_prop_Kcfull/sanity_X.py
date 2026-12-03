import random, mpmath as mp
from pointwise_test import Xnum, Qs, sample
mp.mp.dps=60
def Xformula(x,y,g,rho,eta,tau,C):
    Q1,Q2,Q3=Qs(x,y,rho,eta); a=(tau,1-2*tau,tau); vr=(rho-eta**2,rho,rho); c=(1+rho-2*eta,1+rho-eta,1+rho)
    return C*g*g*rho**g*(x*y)**(g-1)+g*sum(a[k]*Q**(g-2)*((1-g)*vr[k]+g*c[k]*Q) for k,Q in enumerate((Q1,Q2,Q3)))
rng=random.Random(7); w=0
for k in range(300):
    g,rho,eta,tau,C,p,a,x,u=sample(rng,k%7)
    for P in ((x,1-u),(1-u,x)):
        A=Xnum(*P,g,rho,eta,tau,C); B=Xformula(*P,g,rho,eta,tau,C); w=max(w,abs(A-B)/abs(B))
print("max rel diff numeric vs eq:X", mp.nstr(w,5))
