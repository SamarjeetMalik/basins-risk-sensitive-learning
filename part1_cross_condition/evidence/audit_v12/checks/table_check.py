# re-adds tab:sharpruns from the saved label arrays counted by relabel (not from the logs)
import re
D='/HOME/Downloads/Projects/CPT-fixes/ec2027/audit_v12/labels/'; T={}
for fn in('relabel_small_FIRST.out','relabel_H_all.out'):
    for l in open(D+fn):
        n=l.split()[0]; k={'sh_T':'T','sh_S':'S','sh_U':'UQ','sh_P':'PQL','sh_Q':'PQL','sh_L':'PQL','sh_H':'H','lo_B':'B','lo_C':'B'}[n[:4]]
        c={int(a):int(b) for a,b in re.findall(r' (\d):(\d+)',l.split('|')[0])}; q=T.setdefault(k,[0]*8); q[0]+=1
        for i in range(1,7): q[i]+=c[i]
        q[7]+=int(re.search(r'boxes (\d+)',l)[1])
for k,q in T.items(): print(k,'runs',q[0],'boxes',q[7],'F<=0',q[1],'NS/psi>=0',q[2],'UQ',q[3],'X',q[4],'empty',q[5],'hand',q[6])
print(sum(q[7] for q in T.values()))
