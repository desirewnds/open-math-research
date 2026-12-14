"""Exact finite checks for the local sharp-distance manuscript (standard library)."""

from collections import deque
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import isqrt


def certify_edge(a, s, j, inner, outer):
    """Check four supplied factors directly, independently of how they were found."""
    x, y = inner
    u, v = outer
    assert a <= x < y and a <= u < v
    assert j > 0 and x + y == s and u + v == s + j
    assert x * y == u * v
    offset = s - 2 * a
    assert offset**2 - 4 * a * j == (y - x)**2 + 4 * (u - a) * (v - a)


def complete_finite_graph(a):
    """Contract all target sums to H. Enumerate every possible incident product."""
    tail = 6 * a + 30
    graph = {s: set() for s in range(2 * a + 1, tail + 1)}
    products = {x * (s - x) for s in range(2 * a + 1, tail)
                for x in range(a, (s - 1) // 2 + 1)}
    witnesses = 0
    for product in products:
        factorizations = [(x + product // x, x, product // x)
                          for x in range(a, isqrt(product - 1) + 1)
                          if product % x == 0]
        for left, right in combinations(sorted(factorizations), 2):
            s, x, y = left
            t, u, v = right
            if s >= tail:
                continue
            certify_edge(a, s, t - s, (x, y), (u, v))
            endpoint = min(t, tail)
            graph[s].add(endpoint)
            graph[endpoint].add(s)
            witnesses += 1
    return graph, witnesses


def tail_distances(a, graph):
    tail = 6 * a + 30
    distance = {tail: 0}
    queue = deque([tail])
    while queue:
        v = queue.popleft()
        for u in graph[v]:
            if u not in distance:
                distance[u] = distance[v] + 1
                queue.append(u)
    return distance


@cache
def log_upper_unit(r, terms=12):
    """Rational upper bound for log(r), 1 <= r <= 2, via the atanh series."""
    assert 1 <= r <= 2
    z = (r - 1) / (r + 1)
    total = sum(2 * z**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    return total + 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))


def log_upper(q):
    exponent = 0
    while q >= 2:
        q /= 2
        exponent += 1
    return exponent * log_upper_unit(Fraction(2)) + log_upper_unit(q)


def check_finite():
    finite = unreachable = witnesses = 0
    parameters = list(range(1, 49)) + [64]
    for a in parameters:
        graph, count = complete_finite_graph(a)
        witnesses += count
        distances = tail_distances(a, graph)
        for offset in range(1, 4 * a + 1):
            s = 2 * a + offset
            if s not in distances:
                unreachable += 1
                continue
            q = Fraction(4 * a, offset)
            upper_for_lower_bound = q + log_upper(q) + 1 / (2 * q) - Fraction(3, 2)
            assert distances[s] >= upper_for_lower_bound
            finite += 1
        if a in (32, 64):
            offset = {32: 14, 64: 23}[a]
            assert (offset - 1)**4 < a**3 <= offset**4
            assert not graph[2 * a + offset]
            print(f"isolated: a={a} D={offset} sum={2 * a + offset} degree=0")
    print(f"complete graphs: a=1..48 and 64; witnesses={witnesses}; "
          f"finite offsets checked={finite}; unreachable offsets={unreachable}")


def rectangle_step(a, offset):
    """Construct one step by the floor choice and the fixed-p tail from the proof."""
    s = 2 * a + offset
    near = 4 * offset < a
    p = 2 * a // offset if near else 16
    d = 2 * p + 1
    # Strict cutoff in the near range, inclusive cutoff in the final range.
    largest = (p * offset - a - int(near)) // (p * p)
    j = largest - (largest + 2 * s) % d
    if 2 * p * (p + 1) * j == s:
        assert not near
        j -= d
    t, remainder = divmod(s - p * j, d)
    assert remainder == 0
    inner = tuple(sorted(((p + 1) * t, p * (t + j))))
    outer = (p * t, (p + 1) * (t + j))
    return j, inner, outer


def check_boundary_paths():
    for k in (1000, 1600, 2500, 4096):
        a, start = k**4, k**3
        offset, steps = start, 0
        tail = 6 * a + 30
        digest = sha256()
        while 2 * a + offset < tail:
            s = 2 * a + offset
            j, inner, outer = rectangle_step(a, offset)
            certify_edge(a, s, j, inner, outer)
            assert 4 * inner[0] * inner[1] < tail**2
            if 4 * offset < a:
                assert offset**3 >= 1000 * a**2
                assert 8 * a * j >= offset**2
                loss = offset**2 - 4 * a * j
                assert 2 * a**2 * offset * loss <= offset**5 + 48 * a**4
            else:
                assert 128 * j >= a
            record = " ".join(map(str, (s, j, *inner, *outer))) + "\n"
            digest.update(record.encode("ascii"))
            offset += j
            steps += 1
        print(f"boundary path: k={k} a={a} D={start} steps={steps} "
              f"final_offset={offset} sha256={digest.hexdigest()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled for the certificate checks.")
    check_finite()
    check_boundary_paths()
