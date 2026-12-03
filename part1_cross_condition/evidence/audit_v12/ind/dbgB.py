import numpy as np
def ev(g,t,E,om,s,w,h,swap=False):
    k=1-g;P=1-2*g;R=om*E*E;u=1-s;A=R*s*s+2*E*s*u+u*u;B=R*s*s+u*u;Q=B+E*s*u;V=u+(E-R)*s
    F=t*(((E-R)*s+(1-E)*u)*A**-k+(u-R*s)*B**-k)+(1-2*t)*V*Q**-k
    G=t*(A**(-1-k)*(2*k*s*(E*E-R)+P*(1-E)*A)-B**(-1-k)*(2*k*s*R-P*B))+(1-2*t)*Q**(-1-k)*(k*V*(E*s+2*u)-Q)
    x,y=(s*w,h) if not swap else (h,s*w); a,b=1-x,1-y
    q3=R*x*y+a*b;q2=q3+E*a*y;q1=q2+E*x*b;K=s**-g*(w*h)**-k
    X=t*(k*(R-E*E)*q1**(-1-k)+g*(1+R-2*E)*q1**-k)+(1-2*t)*(k*R*q2**(-1-k)+g*(1+R-E)*q2**-k)+t*(k*R*q3**(-1-k)+g*(1+R)*q3**-k)
    return F,G,X,g*K*F
for s in np.linspace(.7,1,13): print(s,ev(.485,.4995,.8940,.3002,s,1.4e-4,.3907))
