from itertools import permutations
from collections import Counter
from pathlib import Path
from random import Random
import json

def cycles(w):
    output = []
    record = -1
    for x in w:
        if x > record:
            output.append([])
            record = x
        output[-1].append(x)
    return output

def fixed(w):
    return [c[0] for c in cycles(w) if len(c) == 1]

def first_low(w, N):
    return next((j for j, x in enumerate(w) if x <= N), len(w))

def C(w, N):
    return not any((x > N for x in fixed(w)))

def D(w, N):
    return not fixed(w[:first_low(w, N)])

def rotate(w, N):
    w = tuple(w)
    j = first_low(w, N)
    if not fixed(w[:j]):
        return w
    assert N > 0 and j > 0
    assert fixed(w[:j]) == [w[j - 1]]
    a = w[j - 1]
    k = next((i for i in range(j, len(w)) if w[i] > a), len(w))
    return w[:j - 1] + w[j:k] + (a,) + w[k:]

def unrotate(w, N):
    w = tuple(w)
    ordinary = [x for x in fixed(w) if x > N]
    if not ordinary:
        return w
    a = max(ordinary)
    j, k = (first_low(w, N), w.index(a))
    assert j < k
    return w[:j] + (a,) + w[j:k] + w[k + 1:]

def transfer(w):
    w = tuple(w)
    fs = fixed(w)
    if not fs:
        return w
    n, m = (len(w), max(fs))
    N, p = (m - 1, n - m)
    reduced = tuple((x - (x > m) for x in w if x != m))
    assert C(reduced, N)
    v = rotate(reduced, N)
    assert D(v, N)
    j = first_low(v, N)
    label = lambda x: p + 1 + x if x <= N else x - N
    return tuple((label(x) for x in v[:j])) + (p + 1,) + tuple((label(x) for x in v[j:]))

def untransfer(w):
    w = tuple(w)
    fs = fixed(w)
    if not fs:
        return w
    n, t = (len(w), min(fs))
    p, N = (t - 1, n - t)
    reduced = tuple((N + x if x < t else x - t for x in w if x != t))
    assert D(reduced, N)
    v = unrotate(reduced, N)
    assert C(v, N)
    cs = [tuple((x + (x > N) for x in c)) for c in cycles(v)]
    cs.append((N + 1,))
    return tuple((x for c in sorted(cs, key=lambda c: c[0]) for x in c))
