"""Finite tests for the minimum-order construction. Python 3.10+."""
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def block(r, T, t):
    n = r + T
    graph = [0] * n

    def edge(i, j):
        assert i != j and not (graph[i] >> j & 1)
        graph[i] |= 1 << j
        graph[j] |= 1 << i

    if t < 2:
        q = 5 - t
        for i in range(q):
            edge(i, (i + 1) % q)
        for i in range(q, T):
            edge(i, 0)
        mark = T if t == 0 else q
    else:
        for i in range(1, t + 1):
            edge(0, i)
        for i in range(t, T):
            edge(i, i + 1)
        mark = 0
    for i in range(T + 1, n):
        for j in range(i):
            edge(i, j)

    clique = [mark] + list(range(T + 1, n))
    assert len(clique) == r
    assert all(graph[i] >> j & 1 for i, j in combinations(clique, 2))
    common = (1 << n) - 1
    for i in clique:
        common &= graph[i]
    assert common.bit_count() == t
    assert all(not graph[i] & common for i in range(n) if common >> i & 1)

    @lru_cache(None)
    def counts(mask):
        if not mask:
            return (1,)
        i = mask.bit_length() - 1
        x, y = counts(mask ^ (1 << i)), counts(mask & graph[i])
        return tuple((x[j] if j < len(x) else 0) +
                     (y[j-1] if 1 <= j <= len(y) else 0)
                     for j in range(max(len(x), len(y) + 1)))

    def b(j):
        return comb(r - 1, j) if 0 <= j < r else 0

    assert counts((1 << n) - 1) == tuple(
        b(j) + (T + 1)*b(j-1) + T*b(j-2) for j in range(r + 2))
    return tuple(sorted(x.bit_count() for x in graph))


if __name__ == "__main__":
    total = 0
    for r in range(1, 9):
        for T in range(5, 37):
            assert len({block(r, T, t) for t in range(T + 1)}) == T + 1
            total += T + 1
    print(total, "blocks: clique counts, degree multisets and marked clique neighbourhoods")
