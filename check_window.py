"""Finite check of Theorem 17 by isomorphism classes and distinct representatives.
Uses only Python 3.10+ and the printed table of corrections.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical(graph):
    # Every isomorphism preserves degree and the multiset of neighbour degrees.
    degree = [x.bit_count() for x in graph]
    groups = defaultdict(list)
    for i, adj in enumerate(graph):
        groups[degree[i], tuple(sorted(degree[j] for j in vertices(adj)))].append(i)
    choices = (permutations(groups[key]) for key in sorted(groups))
    best = None
    multiplicity = 0
    for blocks in product(*choices):
        order = sum(blocks, ())
        word = 0
        for i, vertex in enumerate(order):
            for j in order[:i]:
                word = (word << 1) | ((graph[vertex] >> j) & 1)
        if best is None or word < best:
            best, multiplicity = word, 1
        elif word == best:
            multiplicity += 1
    return best, multiplicity


def next_order(graphs, n):
    classes = {}
    for graph in graphs:
        for last in range(1 << (n - 1)):
            new = tuple(row | (((last >> i) & 1) << (n - 1)) for i, row in enumerate(graph)) + (last,)
            label, aut = canonical(new)
            if label in classes:
                assert classes[label][1] == aut
            classes[label] = new, aut
    labelled = Counter()
    for graph, aut in classes.values():
        assert factorial(n) % aut == 0
        labelled[sum(row.bit_count() for row in graph) // 2] += factorial(n) // aut
    edges = comb(n, 2)
    assert [labelled[e] for e in range(edges + 1)] == [comb(edges, e) for e in range(edges + 1)]
    return [g for g, _ in classes.values()]


def census(graph):
    # One subset per clique. Retain all independent common neighbourhood sizes.
    full = (1 << len(graph)) - 1
    vector = [0] * 9
    marks = set()
    for subset in range(1, full + 1):
        if any((graph[i] & subset) != (subset ^ (1 << i)) for i in vertices(subset)):
            continue
        r = subset.bit_count()
        vector[r] += 1
        common = full
        for i in vertices(subset):
            common &= graph[i]
        if all(not (graph[j] & common) for j in vertices(common)):
            marks.add((r, common.bit_count()))
    return tuple(vector), marks


def attainable(choices):
    # Successive augmenting paths match sizes 0,...,T to distinct unmarked graphs.
    owner = {}
    def place(t, seen):
        for graph in choices.get(t, ()):
            if graph in seen:
                continue
            seen.add(graph)
            if graph not in owner or place(owner[graph], seen):
                owner[graph] = t
                return True
        return False

    for t in range(9):
        if not place(t, set()):
            break
        yield t


def check():
    source = Path(__file__).with_name("graph-profiles.tex").read_text(encoding="utf-8")
    label = r"\label{thm:window}"
    assert source.count(label) == 1
    block = source.split(label)[1].split(r"\end{theorem}", 1)[0]
    other = Path(__file__).with_name("graph-profiles-supplement.tex").read_text(encoding="utf-8")
    def table(text):
        # The two rows have different meanings. Validate labels, column order and entries.
        tables = re.findall(r"\\begin\{array\}\{c\|rrrrrr\}(.*?)\\end\{array\}", text, re.S)
        rows, = [t for t in tables if r"\delta" in t]
        rows = re.sub(r"\s+", "", rows).replace(r"\hline", "").split(r"\\")
        assert rows[0] == r"T&0&1&2&3&4&\ge5"
        assert [x.split("&")[0] for x in rows[1:]] == [r"\delta\(r=1)", r"\delta\(r\ge2)"]
        return [r[r.index("&"):] for r in rows[1:]]
    correction = table(block)
    assert correction == table(other) == ["&0&2&2&1&1&0", "&0&2&1&1&0&0"]
    assert r"M_d(0)=1" in block and r"c_*=r+T+\delta" in block
    graphs, counts = [()], {}
    tests = bounds = singles = 0
    for n in range(8):
        if n:
            graphs = next_order(graphs, n)
        candidates = defaultdict(lambda: defaultdict(set))
        vectors = set()
        for i, graph in enumerate(graphs):
            vector, marks = census(graph)
            vectors.add(vector)
            for r, t in marks:
                candidates[r, vector][t].add(i)
        windows = defaultdict(set)
        for (r, vector), choices in candidates.items():
            for t in attainable(choices):
                windows[r, t].add(vector)
        for d in range(3, 9):
            counts[n, d] = len({(v[2], v[d]) for v in vectors})
            for r in range(1, 9):
                for t in range(9):
                    delta = int(correction[int(r > 1)].split("&")[1 + min(t, 5)])
                    threshold = r + t + delta
                    size = len({(v[2], v[d]) for v in windows[r, t]})
                    assert (size > 0) == (n >= threshold), (n, d, r, t, size)
                    tests += 1
                    if n >= threshold:
                        assert size >= counts[n - threshold, d], (n, d, r, t)
                        bounds += 1
                    if n == r + t and delta == 0:
                        assert size == 1, (n, d, r, t)
                        singles += 1
        print("order", n, "isomorphism classes", len(graphs), "clique vectors", len(vectors))
    assert list(attainable({0: {1}, 1: {1}})) == [0]
    assert list(attainable({0: {1, 2}, 1: {1}})) == [0, 1]
    print("PASS threshold", tests, "lower bound", bounds, "singleton", singles)


if __name__ == "__main__":
    check()
