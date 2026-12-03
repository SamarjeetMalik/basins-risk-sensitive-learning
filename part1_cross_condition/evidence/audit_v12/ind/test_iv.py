import subprocess,random,mpmath as mp,sys
mp.mp.prec=200; random.seed(12)
xs=[random.uniform(-299,299) for _ in range(150000)]+[10**random.uniform(-59,59) for _ in range(150000)]+[1+random.uniform(-1,1)*10**random.uniform(-17,-1) for _ in range(50000)]+[i/256 for i in range(150,400)]+[(1+d)*2.0**.5 for d in (-1e-4,-1e-9,0,1e-9,1e-4)]+[1.4142,1.41420001]
out=subprocess.run(['./test_iv'],input='\n'.join(x.hex() for x in xs),capture_output=True,text=True).stdout.split('\n')
bad=0;n=0;wl=we=0
for x,o in zip(xs,out):
    b1,l,h,b2,el,eh=o.split(); l,h,el,eh=[mp.mpf(float.fromhex(v)) for v in (l,h,el,eh)]
    X=mp.mpf(x)
    if x>0 and b1=='0':
        v=mp.log(X); n+=1
        if not l<=v<=h: bad+=1
        mid=(l+h)/2; wl=max(wl,abs(mid-v)/((h-l)/2))
    if b2=='0':
        v=mp.exp(X); n+=1
        if not el<=v<=eh: bad+=1
        mid=(el+eh)/2; we=max(we,abs(mid-v)/((eh-el)/2))
print('tests',n,'violations',bad,'largest error as a fraction of the padding: log',mp.nstr(wl,4),'exp',mp.nstr(we,4))
