"""Read the finite witnesses directly from the paper and the order certificates."""
from pathlib import Path
from ast import literal_eval
from itertools import combinations
from collections import Counter
import re
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Enable assertions")
def graphs():
    text=(root/'graph-profiles-supplement.tex').read_text()
    part=text.split(r'\emph{The exceptional orders.}')[1].split(r'\bottomrule')[0]
    table=part.split(r'\midrule')[1].replace('\\\\\n&&&',' ')
    rows=re.findall(r'(\d)&(\d)&(\d)&(.*?)\\\\',table,re.S)
    assert [(a,b,c) for a,b,c,_ in rows]==list(map(tuple,['114','125','225','135','146','246']))
    source=(root/'lean'/'SeedCases.lean').read_text()
    seen=0
    for q,T,k,row in rows:
        rec=source.split('theorem kit'+q+T+' : Seed '+q+' '+T+' '+k+' :=')[1].splitlines()[1]
        q,T,k=map(int,(q,T,k))
        assert f'graph {k} (' in rec
        masks=list(map(int,re.findall(r'(?:then |else )(\d+)',rec)))
        marks=re.findall(r'\{([0-9,]+)\}',rec)
        blocks=re.findall(r'((?:[0-5]{2}\\,)+)\[([0-5]+)\]',row)
        assert len(blocks)==len(masks)==len(marks)==T+1
        counts=set()
        hist=set()
        for t,(words,mark) in enumerate(blocks):
            edges=[tuple(map(int,a)) for a in words.split(r'\,') if a]
            assert all(i<j<k for i,j in edges)
            assert len(edges)==len(set(edges)) and sum(1<<(6*i+j) for i,j in edges)==masks[t]
            assert marks[t]==','.join(mark) and len(set(mark))==len(mark)==q
            U=list(map(int,mark))
            near=[set() for _ in range(k)]
            for i,j in edges:
                near[i].add(j)
                near[j].add(i)
            def complete(s):return all(j in near[i] for i,j in combinations(s,2))
            assert complete(U)
            C=set.intersection(*(near[i] for i in U))
            assert len(C)==t and all(not C&near[i] for i in C)
            counts.add(tuple(sum(map(complete,combinations(range(k),i))) for i in range(1,k+1)))
            hist.add(tuple(sorted(map(len,near))))
            seen+=1
        assert len(counts)==1 and len(hist)==T+1
        print("q, T, k:",q,T,k,"clique counts:",counts.pop())
    print(seen,"marked graphs agree with the Lean data, with distinct degree multisets in each row.")

if __name__=="__main__":
    graphs()
