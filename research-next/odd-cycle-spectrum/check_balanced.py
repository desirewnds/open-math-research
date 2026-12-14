"""Exact integer checks for balanced-products.md. No external dependencies."""

from collections import defaultdict, deque
from math import gcd, isqrt


def direct_graph(a, largest_sum):
    """Keep a spanning star of all represented sums of each product."""
    cap = largest_sum * largest_sum // 4
    first_pair = {}
    graph = defaultdict(list)
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, cap // x + 1):
            product = x * y
            if product not in first_pair:
                first_pair[product] = (x, y)
                continue
            outer = first_pair[product]
            inner = (x, y)
            small, large = sum(inner), sum(outer)
            assert small < large
            graph[small].append((large, outer, inner))
            graph[large].append((small, outer, inner))
    return graph


def vertices_reached(graph, start):
    seen = {start}
    queue = deque([start])
    while queue:
        for other in graph.get(queue.popleft(), ()):
            if other not in seen:
                seen.add(other)
                queue.append(other)
    return seen


def check_cut_paths():
    cases = []
    for a in (32, 53, 54, 64, 100):
        tail = 6 * a + 30
        graph = direct_graph(a, tail - 1)
        roots = sorted(s for s in graph if s >= tail)
        following = dict.fromkeys(roots)
        queue = deque(roots)
        while queue:
            large = queue.popleft()
            for small, outer, inner in graph[large]:
                if small not in following:
                    following[small] = (large, outer, inner)
                    queue.append(small)

        m = min(following)
        if a in (53, 54, 100):
            assert m == {53: 132, 54: 132, 100: 229}[a]
        path = []
        current = m
        while current < tail:
            target, outer, inner = following[current]
            path.append((current, target, outer, inner))
            current = target

        for cut in range(m, tail):
            s, other, outer, inner = next(
                edge for edge in path if edge[0] <= cut < edge[1]
            )
            t = gcd(outer[0], inner[0])
            p = outer[0] // t
            u = inner[0] // t - p
            v = inner[1] // p - t
            assert min(p, t, u, v) > 0
            assert p * t >= a
            assert inner == ((p + u) * t, p * (t + v))
            assert outer == (p * t, (p + u) * (t + v))
            jump = u * v
            n = (2 * p + u) * (2 * t + v)
            assert jump == other - s and n == s + other
            assert 4 * a * jump <= (s - 2 * a) ** 2
            assert abs(n - 2 * cut) <= jump
            assert max(2 * p + u, 2 * t + v) <= 2 * (cut - 2 * a)
        cases.append((a, m, tail - m))
    return cases


def odd_pairs(d, e, v):
    assert d % 2 == 1 and (e - v) % 2 == 0
    p, t = (d - 1) // 2, (e - v) // 2
    assert p > 0 and t > 0 and v > 0
    return ((p + 1) * t, p * (t + v)), (p * t, (p + 1) * (t + v))


def check_pair(a, one_sum, other_sum, inner, outer):
    assert min(*inner, *outer) >= a
    assert inner[0] != inner[1] and outer[0] != outer[1]
    assert inner[0] * inner[1] == outer[0] * outer[1]
    assert sum(inner) == min(one_sum, other_sum)
    assert sum(outer) == max(one_sum, other_sum)


def check_odd_conversion():
    strict = removed_twos = degenerate = excluded_divisors = 0
    for s in range(12, 401):
        for v in range(1, 37):
            n = 2 * s + v
            for factor in range(3, isqrt(n) + 1):
                if n % factor:
                    continue
                d = factor
                while d % 2 == 0:
                    d //= 2
                e = n // d
                if d < 3 or e <= v:
                    continue
                inner, outer = odd_pairs(d, e, v)
                assert 4 * outer[0] == 2 * s + 2 * v - e - d * v
                assert (inner[0] == inner[1]) == (e == d * v)
                if inner[0] == inner[1]:
                    assert (2 * s) % v == 0
                    degenerate += 1
                    continue
                check_pair(outer[0], s, s + v, inner, outer)
                strict += 1
                removed_twos += d != factor
                excluded_divisors += (2 * s) % v == 0
    assert min(strict, removed_twos, degenerate, excluded_divisors) > 0
    return strict, removed_twos, degenerate, excluded_divisors


def check_family(a, length):
    root = isqrt(a - 1) + 1
    anchor_count = edge_count = vertex_count = 0
    for q in range(2 * root + 6 * length + 3, 2 * root + 7 * length + 4, 2):
        graph = defaultdict(set)

        def record(x, y, d, e):
            assert x + y == d * e
            inner, outer = odd_pairs(d, e, abs(y - x))
            check_pair(a, x, y, inner, outer)
            graph[x].add(y)
            graph[y].add(x)

        base = {
            h: (q * q - 1) // 2 - 2 * h * (h - 1) + h % 2
            for h in range(1, length + 2)
        }
        anchor = base[1]
        assert base[1] - base[length + 1] >= 2 * length * length
        for shift in range(0, length + 1, 4):
            for h in range(1, length + 1):
                sign = 1 if h % 2 == 1 else -1
                x = base[h] + sign * shift
                y = base[h + 1] - sign * shift
                record(x, y, q - 2 * h, q + 2 * h)
                if shift == 0:
                    assert x > y
            if shift + 4 <= length:
                x = anchor + shift
                middle = q * q - 4 - x
                record(x, middle, q - 2, q + 2)
                record(middle, x + 4, q, q)
        assert len(vertices_reached(graph, anchor)) == len(graph)
        assert 32 * len(graph) >= length * length
        anchor_count += 1
        edge_count += sum(map(len, graph.values())) // 2
        vertex_count += len(graph)
    return anchor_count, edge_count, vertex_count


def check_finite_example():
    a, cut = 10_000, 20_427
    raw = direct_graph(a, cut)
    graph = {}
    for s, edges in raw.items():
        destinations = {entry[0] for entry in edges}
        assert all((s <= cut) == (t <= cut) for t in destinations)
        if s <= cut:
            graph[s] = destinations
    sizes = []
    remaining = set(graph)
    while remaining:
        component = vertices_reached(graph, min(remaining))
        sizes.append((len(component), min(component), max(component)))
        remaining.difference_update(component)
    return len(sizes), max(sizes)


if __name__ == "__main__":
    print("Actual tail paths (a, m, cuts):", check_cut_paths())
    print("Odd map (strict, stripped, degenerate, strict with v dividing 2s):",
          check_odd_conversion())
    print("Direct finite example (non-singleton components, largest):",
          check_finite_example())
    for a, length in ((1000, 16), (10**6, 24), (10**12 + 39, 32),
                      (10**40 + 17, 48)):
        print(f"Family a={a}, T={length} (anchors, edges, vertices per-anchor summed):",
              check_family(a, length))
