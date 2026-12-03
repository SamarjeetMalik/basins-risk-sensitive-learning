"""Refine the failed leaves of a cover run by up to EXTRA more levels (parallel)."""
import sys, json, time
from multiprocessing import Pool
import cover_mid as CM
import sys as _s
EXTRA=int(_s.argv[3]) if len(_s.argv)>3 else 3
def work(item):
    box,_=item
    st=dict(ok=0,fail=0,skipped=0,failboxes=[]); out=[]
    CM.cover(box,0,EXTRA,st,out)
    return st["ok"],st["fail"],st["failboxes"],out
if __name__=="__main__":
    src=sys.argv[1]; tag=sys.argv[2]
    d=json.load(open(src)); items=d["failed"]; t0=time.time(); res=[]
    with Pool(10) as P:
        for k,r in enumerate(P.imap_unordered(work,items,chunksize=8)):
            res.append(r)
            if k%1000==0: print(k,len(items),"%.0fs"%(time.time()-t0),"ok",sum(x[0] for x in res),"fail",sum(x[1] for x in res),flush=True)
    print("DONE refined",len(items),"ok",sum(r[0] for r in res),"fail",sum(r[1] for r in res),"time %.0fs"%(time.time()-t0))
    json.dump(dict(certified=[c for r in res for c in r[3]],failed=[f for r in res for f in r[2]]),open("../logs/cover_refine_%s.json"%tag,"w"))
