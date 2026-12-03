import re, os
H = os.path.dirname(os.path.abspath(__file__)); T = open(H+'/out2/ALL.txt').read()
b = [int(x) for x in re.findall(r'certified boxes (\d+)', T)]; e = [int(x) for x in re.findall(r'evaluations (\d+)', T)]; s = [float(x) for x in re.findall(r'; ([\d.]+)s, \d+ threads', T)]; c = re.findall(r'VERDICT (\w+): PROVED', T)
print(len(c), 'cases proved:', ' '.join(c), '; volume = 1 in', T.count('adds up to 1: yes'), '; boxes', sum(b), '; evaluations', sum(e), '; wall seconds (includes time asleep)', round(sum(s), 1), '; deepest', max(int(x) for x in re.findall(r'deepest (\d+)', T)))
L = open(H+'/../labels/relabel_all.out').read(); d = [list(map(int, m)) for m in re.findall(r'(\d+) boxes: direct (\d+), after cutting (\d+) \((\d+) cuts, deepest (\d+)\), used F_R<=0 in (\d+), FAILED (\d+)', L)]
print('label check:', len(d), 'runs; boxes', sum(x[0] for x in d), 'direct', sum(x[1] for x in d), 'after cutting', sum(x[2] for x in d), 'cuts', sum(x[3] for x in d), 'deepest', max(x[4] for x in d), 'F_R<=0 used', sum(x[5] for x in d), 'failed', sum(x[6] for x in d))
