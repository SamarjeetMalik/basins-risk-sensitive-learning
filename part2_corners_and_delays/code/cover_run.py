"""Parallel driver: cover a 4-D domain by root boxes, each refined adaptively by cover_mid.cover."""
import sys, json, time, itertools
from multiprocessing import Pool
import cover_mid as CM
MAXD=6
def _init(m):
    global MAXD
    MAXD=m
def work(box):
    st=dict(ok=0,fail=0,skipped=0,failboxes=[]); out=[]
    if box["rho"][1] <= (1-box["tau"][1])*box["eta"][0]: return box, 0, 0, 1, [], []
    CM.cover(box,0,MAXD,st,out)
    return box, st["ok"], st["fail"], st["skipped"], st["failboxes"], out
if __name__=="__main__":
    lo=list(map(float,sys.argv[1:9])); n=list(map(int,sys.argv[9:13])); MAXD=int(sys.argv[13]); tag=sys.argv[14]
    keys=["g","rho","eta","tau"]
    edges=[[lo[2*k]+(lo[2*k+1]-lo[2*k])*i/n[k] for i in range(n[k]+1)] for k in range(4)]
    roots=[{keys[k]:(edges[k][idx[k]],edges[k][idx[k]+1]) for k in range(4)} for idx in itertools.product(*[range(nn) for nn in n])]
    t0=time.time(); res=[]
    with Pool(10, initializer=_init, initargs=(MAXD,)) as P:
        for k,r in enumerate(P.imap_unordered(work, roots, chunksize=4)):
            res.append(r)
            if k%20==0: print(k,len(roots),"%.0fs"%(time.time()-t0),"ok",sum(x[1] for x in res),"fail",sum(x[2] for x in res)); sys.stdout.flush()
    ok=sum(r[1] for r in res); fail=sum(r[2] for r in res); skip=sum(r[3] for r in res)
    print("DONE roots",len(roots),"certified leaves",ok,"failed leaves",fail,"skipped",skip,"time %.0fs"%(time.time()-t0))
    json.dump(dict(domain=lo,n=n,maxdepth=MAXD,certified=[c for r in res for c in r[5]],failed=[f for r in res for f in r[4]]), open("../logs/cover_run_%s.json"%tag,"w"))
