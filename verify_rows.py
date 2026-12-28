from pathlib import Path
import re, json, sys
from math import comb
root=Path(__file__).resolve().parent
src=(root/'graph-profiles.tex').read_text()
rows=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else root/'logs/rows.json').read_text())
assert len(rows)==7
n_tests=0
for n,r in enumerate(rows,3):
    assert (r['n'],r['labelled'])==(n,2**comb(n,2))
    t=[n,r['M'][0],r['F'][0],r['M'][1],r['F'][1]]
    t.extend((t[2]-t[1],t[4]-t[3]))
    assert '\n'+'&'.join(map(str,t))+r'\\' in src
    n_tests+=r['tests']
assert rows[4]['demo']==[0,2,3,6]
print("Table 2 matches for 3 <= n <= 9")
print("Proposition 13, tested rows counting each (n,d,E) once:",n_tests)
print("n=7, d=5, E=18",rows[4]['demo'])
plot=rows[-1]['plot']
points=re.findall(r'\\gprow\{(\d+)\}\{([0-9,]*)\}\{([0-9,]*)\}',src)
assert len(points)==len(plot)==37
def parse(x):return [] if not x else sorted(map(int,x.split(',')))
for e,(k,a,b) in enumerate(points):
    r=plot[e]
    assert int(k)==e and parse(a)==r
    assert parse(b)==sorted(set(range(min(r),max(r)+1))-set(r))
print("Figure 3 matches all",len(points),"rows:",sum(map(len,plot)),"realized and",
      sum(max(r)-min(r)+1-len(r) for r in plot),"missing")
ten=json.loads(Path(sys.argv[2] if len(sys.argv)>2 else root/'logs/ten.json').read_text())
assert ten['extensions']==65537440 and ten['orders'][-1]==12346
tri=ten['byOrder'][0]['values']
assert tri[31]==list(range(28,58))+[59] and tri[32]==list(range(32,61))+[62]
tests10=sum(len(line['checked']) for line in ten['byOrder'])
assert n_tests+tests10==124
print("n=10: tested",tests10,"additional rows. E=31 and 32 verified")
print("Totals: 124 triples and",ten['extensions'],"extensions at order 10")


r9=plot[27]
assert set(range(min(r9),max(r9)+1))-set(r9)=={28,43,46,47,48,49}
assert r'28,43,46,47,48,49' in src
a,b=ten['byOrder'][:2]
v=[10,a['M'],a['F'],b['M'],b['F'],a['H'],b['H']]
assert v==[10,798,899,959,1496,101,537]
assert '\n'+'&'.join(map(str,v))+r'\\' in src
print("Table 2 matches at n=10. All six holes at n=9, E=27 verified.")
