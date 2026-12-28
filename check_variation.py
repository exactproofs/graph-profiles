"""Direct checks of the marked-clique construction in Theorem 17."""
from math import comb
from itertools import combinations as choose
if not __debug__: raise RuntimeError("Enable assertions")

def graph(n):return [set() for _ in range(n)]
def connect(g,i,j):
    assert i!=j
    g[i].add(j);g[j].add(i)
def allgraphs(n):
    E=list(choose(range(n),2))
    for mask in range(1<<len(E)):
        g=graph(n)
        for p,(i,j) in enumerate(E):
            if mask>>p&1:connect(g,i,j)
        yield g
def clique(g,C):
    return all(j in g[i] for i,j in choose(C,2))
def vector(g):
    counts=[0]*(len(g)+1)
    def visit(size,left):
        counts[size]+=1
        while left:
            i=left.pop()
            visit(size+1,left & g[i])
    visit(0,set(range(len(g))))
    return tuple(counts)
def pair(g,d):
    v=vector(g)+(0,)*d
    return v[2],v[d]
def add(g,h):
    return g+[{v+len(g) for v in ns} for ns in h]
def hist(g):
    return tuple(sorted((len(s),sum(v in g[u] for u,v in choose(s,2))) for s in g))
def common(g,U):
    assert clique(g,U) and U
    X=set.intersection(*(g[i] for i in U))
    assert all(not(g[v]&X) for v in X)
    return X
def build(r,T,t):
    g=graph(r+T+3)
    J=range(r-1)
    for i in J:
        for j in range(i+1,len(g)):connect(g,i,j)
    a,b=r-1,r
    for j in range(T):connect(g,a if j<t else b,r+1+j)
    connect(g,b,len(g)-2);connect(g,b,len(g)-1)
    connect(g,len(g)-2,len(g)-1)
    return g
def recover(g):
    V={i for i in range(len(g)) if len(g[i])!=len(g)-1}
    sizes=[]
    while V:
        C={V.pop()}
        while True:
            x=V & set.union(*(g[i] for i in C))
            if not x:break
            C.update(x);V-=x
        if not any(clique(g,s) for s in choose(C,3)):sizes.append(len(C))
    assert len(sizes)==1
    return sizes[0]-1
cases=0;free=0; sets=0
for r in range(1,8):
    for T in range(11):
        gs=[build(r,T,t) for t in range(T+1)]
        for t,g in enumerate(gs):
            assert len(g)==r+T+3
            assert len(common(g,tuple(range(r))))==t==recover(g)
            v=vector(g)
            for i,n in enumerate(v):
                c=lambda j:comb(r-1,j) if 0<=j<r else 0
                assert n==c(i)+(T+4)*c(i-1)+(T+3)*c(i-2)+c(i-3)
            cases+=1
        if r>3 or T>5:continue
        for m in range(5):
            out={d:set() for d in (3,4,5)}
            base={d:set() for d in out}
            for h in allgraphs(m):
                unions=[add(g,h) for g in gs]
                assert len({hist(u) for u in unions})==T+1
                vv=[vector(u) for u in unions]
                assert len(set(vv))==1
                for d in out:
                    base[d].add(pair(h,d));out[d].add((vv[0][2],(vv[0]+(0,)*d)[d]))
                free+=len(gs)
            assert all(len(out[d])==len(base[d]) for d in out)
            sets+=len(out)
print("Local blocks, unions checked by histogram and profile-set comparisons:",cases,free,sets)

assert (cases,free,sets)==(462,4788,270)
for t in range(5):
    assert vector(build(2,4,t))==(1,9,15,8,1,0,0,0,0,0)
print("All five unmarked graphs distinguished at r=2, T=4")


# Reconstruct the five printed examples, including the omitted universal vertex.
from pathlib import Path
import re
def verify_diagram(source):
    picture=source.split(r"\begin{picture}(390,67)",1)[1].split(r"\end{picture}",1)[0]
    groups=re.split(r"\$t=([0-4])\$\}\}",picture)
    assert len(groups)==11
    for t in range(5):
        number,code=groups[1+2*t:3+2*t]
        assert int(number)==t
        v=[(int(x),int(y)) for x,y in re.findall(r"\\put\((\d+),(\d+)\)\{\\circle\*",code)]
        assert len(set(v))==len(v)==8
        mark,=re.findall(r"\\put\((\d+),24\)\{\\color\{sea\}\\circle\{10\}",code)
        g=graph(9)
        for i in range(8):connect(g,i,8)
        for x,y,a,b,w in re.findall(r"\\put\((\d+),(\d+)\)\{\\line\((-?\d+),(-?\d+)\)\{(\d+)\}",code):
            x,y,a,b,w=map(int,(x,y,a,b,w))
            assert abs(a)==1 and w>=12
            connect(g,v.index((x,y)),v.index((x+a*w,y+b*w)))
        for x,y,u,w,i,j in re.findall(r"\\qbezier\((\d+),(\d+)\)\(([\d.]+),([\d.]+)\)\((\d+),(\d+)\)",code):
            x,y,i,j=map(int,(x,y,i,j))
            assert (2*float(u),2*float(w))==(x+i,y+j)
            connect(g,v.index((x,y)),v.index((i,j)))
        assert len(common(g,[8,v.index((int(mark),24))]))==recover(g)==t
        assert vector(g)==(1,9,15,8,1,0,0,0,0,0)
source=Path(__file__).with_name("graph-profiles-supplement.tex").read_text()
verify_diagram(source)
try:
    verify_diagram(source.replace(r"\qbezier(56,24)(33.5,37.5)(11,51)",r"\qbezier(20,24)(15.5,37.5)(11,51)"))
except AssertionError: pass
else: raise AssertionError("altered first diagram accepted")
print("Five drawings match the graphs; a moved leaf was rejected")
