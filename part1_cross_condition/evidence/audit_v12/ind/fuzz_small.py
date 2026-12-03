import subprocess, sys, random, mpmath as mp
mp.mp.dps=40; random.seed(4)
def phip(g,t,e,l,r):   # -(tau a-part + (1-2tau) q-part), with f differentiated directly by hand-free mpmath
    k=1-g; return mp.diff(lambda r:t*((e-l+(1-e*l)*r)*(1+2*e*r+r*r)**-k+(r-l)*(1+r*r)**-k)+(1-2*t)*(r+e-l)*(1+e*r+r*r)**-k,r)
for C in 'WVU':
    L=subprocess.run(['./fuzz_small',C,'4000','9'],capture_output=True,text=True).stdout.strip().split('\n'); cnt={};bad=0;pts=0
    for line in L:
        w=line.split(); c=int(w[0]); h=[mp.mpf(float.fromhex(x)) for x in w[1:]]; lo,hi=h[::2],h[1::2]; cnt[c]=cnt.get(c,0)+1
        if c==0: continue
        for _ in range(2):
            p=[l if (z:=random.random())<.15 else u if z<.3 else l+(u-l)*mp.mpf(random.random()) for l,u in zip(lo,hi)]
            if C=='W':
                g,B,hh=p; m=B*hh; om=B*B*(1-hh*hh); k=1-g
                if c==5:
                    pts+=1; bad+= (om<=mp.mpf('0.1') and m<=mp.mpf('1.02')); continue
                if om>mp.mpf('0.1') or m>mp.mpf('1.02') or om==0 and m==0: continue
                a,b=om+2*m+m*m,om+m*m
                for et in (0,1,mp.mpf(random.random())): pts+=1; bad+= not 2*k*(1+et*m)*((1-om)*a**(-1-k)-om*b**(-1-k))+(1-2*g)*((1-et)*a**-k+b**-k)>0
            elif C=='V':
                g,e,l,v=p
                if c==5: pts+=1; bad+= e*l<=1; continue
                if e*l>1 or v==0: continue
                for t in (mp.mpf(0),mp.mpf(.5)): pts+=1; bad+= not phip(g,t,e,l,1/v)<0
            else:
                g,t,e,l,r=p
                if c==5: pts+=1; bad+= e*l<=1; continue
                if r<1e-3: continue
                chi=lambda x:(1+x)**(4-2*g)*phip(g,t,e,l,x); pts+=1; x0=chi(r); 
                if c==2: bad+= not x0>=0
                if c==3:
                    d=mp.diff(chi,r,h=mp.mpf(10)**-12); bad+= abs(d)<1e-9
                if c==4: bad+= not mp.diff(chi,r,2,h=mp.mpf(10)**-8)<1e-6
    print(C,'boxes',len(L),'codes',cnt,'points tested',pts,'violations',bad,flush=True)
