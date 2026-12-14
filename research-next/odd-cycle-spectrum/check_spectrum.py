"""Exact graph enumeration and integer witnesses for the short odd-cycle thresholds."""

from collections import defaultdict, deque
from math import isqrt


def represented(a, u, v):
    """Invert the sum and product, independently of the witness generator."""
    s, product = sorted((u, v))
    discriminant = s * s - 4 * product
    if discriminant <= 0:
        return False
    gap = isqrt(discriminant)
    return gap * gap == discriminant and (s - gap) % 2 == 0 and (s - gap) // 2 >= a


def check_cycle(a, vertices):
    assert len(vertices) >= 3 and len(vertices) % 2 and len(set(vertices)) == len(vertices)
    assert min(vertices) >= 1
    for u, v in zip(vertices, vertices[1:] + vertices[:1]):
        assert represented(a, u, v)


def original_graph(a, cutoff):
    graph = defaultdict(set)
    for x in range(a, isqrt(cutoff) + 1):
        for y in range(x + 1, cutoff // x + 1):
            s, product = x + y, x * y
            assert s < product <= cutoff
            graph[s].add(product)
            graph[product].add(s)
    return graph


def explicit_triangle(a):
    s = 4 * a * a - a - 1
    b = a * (s - a)
    return (s, b, a * (b - a))


def triangles(graph):
    upwards = {v: {w for w in neighbours if v < w} for v, neighbours in graph.items()}
    return sorted((s, b, c) for s in upwards for b in upwards[s]
                  for c in upwards[s] & upwards[b])


def cyclic_core(graph, cutoff):
    """Repeatedly remove leaves. Every simple cycle survives."""
    edges = {v: {w for w in graph[v] if w <= cutoff} for v in graph if v <= cutoff}
    leaves = deque(v for v in edges if len(edges[v]) <= 1)
    while leaves:
        v = leaves.popleft()
        for w in edges.pop(v, ()):
            edges[w].remove(v)
            if len(edges[w]) == 1:
                leaves.append(w)
    return edges


def join_branches(parent, u, v):
    left, right = [u], [v]
    while left[-1] != right[-1]:
        left.append(parent[left[-1]])
        right.append(parent[right[-1]])
    return left + right[-2::-1]


def bounded_odd_cycle(graph, cutoff, k):
    """A same-level BFS edge within distance k closes an odd cycle of length <= 2k+1."""
    core = cyclic_core(graph, cutoff)
    for root in sorted(core):
        depth, parent = {root: 0}, {}
        todo = deque([root])
        while todo:
            u = todo.popleft()
            level = depth[u]
            for v in core[u]:
                if v in depth:
                    if depth[v] == level:
                        return join_branches(parent, u, v)
                elif level < k:
                    depth[v], parent[v] = level + 1, u
                    todo.append(v)
    return None


def direct_simple_cycle(graph, cutoff, k):
    """Independent tiny-graph check, by listing simple paths from their least vertex."""
    def search(path):
        here, start = path[-1], path[0]
        if len(path) >= 3 and len(path) % 2 and start in graph[here]:
            return True
        if len(path) == 2 * k + 1:
            return False
        return any(search(path + (v,)) for v in graph[here]
                   if start < v <= cutoff and v not in path)

    return any(search((u,)) for u in graph if u <= cutoff)


def cutoff_by_length(a, graph, ceiling, k):
    low, high = 1, ceiling
    while low < high:
        middle = (low + high) // 2
        if bounded_odd_cycle(graph, middle, k):
            high = middle
        else:
            low = middle + 1
    cycle = bounded_odd_cycle(graph, low, k)
    assert cycle and max(cycle) == low and len(cycle) <= 2 * k + 1
    check_cycle(a, cycle)
    assert bounded_odd_cycle(graph, low - 1, k) is None
    if a <= 3:
        assert direct_simple_cycle(graph, low, k)
        assert not direct_simple_cycle(graph, low - 1, k)
    return low


def check_integer_cycle(a, scale, splits):
    """Test both factorizations at every intermediate product and invert every edge."""
    assert scale >= a
    sums = []
    for i, (x, y) in enumerate(splits):
        assert min(x, y) >= 1 and x != y
        if i == 0:
            sums.append(x + y)
        assert x + y == sums[-1]
        sums.append(1 + x * y)
    assert all(left < right for left, right in zip(sums, sums[1:]))
    assert sums[-1] == scale * (sums[0] - 1)
    vertices = [scale * sums[0]]
    for i, (x, y) in enumerate(splits):
        product = (scale * x) * (scale * y)
        outer = (scale, scale * (sums[i + 1] - 1))
        assert sum(outer) == scale * sums[i + 1] and outer[0] * outer[1] == product
        vertices.extend((product, sum(outer)))
    check_cycle(a, vertices)
    assert max(vertices) == scale ** 3 * (sums[0] - 1) - scale * scale


def tuned_prefix(k, t):
    ell = t * t - 1
    n = 4 * ell - 1
    splits = [(2 * ell - t, 2 * ell + t)]
    z = 1 + splits[0][0] * splits[0][1]
    for _ in range(k - 2):
        splits.append((z // 2 - 1, z // 2 + 1))
        z = 1 + splits[-1][0] * splits[-1][1]
    h, remainder = divmod(z, n)
    assert remainder == 0 and h % 4 == 0
    power = 2 ** (k - 1)
    maximum = n * h * h // 4
    assert maximum * 4 ** (power - 1) == ell ** power * n ** (power - 1)
    return n, h, splits, maximum


def tuned_scale(n, h, j):
    return n * j * (h - j) + h - 2 * j


def try_tuned(a, prefix, j):
    n, h, splits, _ = prefix
    scale = tuned_scale(n, h, j)
    final = (1 + n * j, n * (h - j) - 1)
    check_integer_cycle(a, scale, splits + [final])


def tune_to(a, k):
    """Find the first admissible odd t and the first crossing parameter j at that t."""
    lower, upper = 1, 1
    while tuned_prefix(k, 2 * upper + 1)[-1] < a:
        upper *= 2
    while lower < upper:
        middle = (lower + upper) // 2
        if tuned_prefix(k, 2 * middle + 1)[-1] >= a:
            upper = middle
        else:
            lower = middle + 1
    t = 2 * lower + 1
    prefix = tuned_prefix(k, t)
    n, h, _, maximum = prefix
    assert t > 3 and tuned_prefix(k, t - 2)[-1] < a <= maximum and h < a
    low, high = 1, h // 2
    while low < high:
        j = (low + high) // 2
        if tuned_scale(n, h, j) >= a:
            high = j
        else:
            low = j + 1
    assert tuned_scale(n, h, low - 1) < a <= tuned_scale(n, h, low) <= a + n * h
    try_tuned(a, prefix, low)


def sharp_subsequence(k, t):
    power = 2 ** k
    start = 4 ** (power - 1) * (t * t - 1)
    z, splits = start, []
    for i in range(k):
        gap = t if i == k - 1 else 1
        splits.append((z // 2 - gap, z // 2 + gap))
        z = 1 + splits[-1][0] * splits[-1][1]
    scale = (t * t - 1) * ((start ** (power - 1) - 1) // (start - 1))
    assert 4 ** (power - 1) * z == start ** power - start
    check_integer_cycle(scale, scale, splits)


def main():
    print("a,C_1,C_2,C_3 (complete graph, maximum odd lengths 3,5,7)")
    for a in range(2, 11):
        triangle = explicit_triangle(a)
        ceiling = a * a * (4 * a * a - 2 * a - 2)
        assert triangle[-1] == ceiling
        graph = original_graph(a, ceiling)
        assert triangles(graph) == [triangle]
        check_cycle(a, triangle)
        if a <= 7:
            cutoffs = [cutoff_by_length(a, graph, ceiling, k) for k in range(1, 4)]
            assert cutoffs[0] == ceiling
            print(a, *cutoffs, sep=",")
    print("Unique triangle at the first cutoff: exhaustive for 2 <= a <= 10")
    grid_count = tuned_count = sharp_count = 0
    for k in range(2, 8):
        for t in (3, 5, 7, 9, 11):
            prefix = tuned_prefix(k, t)
            n, h, _, _ = prefix
            for j in (1, h // 4, h // 2 - 1, h // 2):
                try_tuned(tuned_scale(n, h, j), prefix, j)
                grid_count += 1
        for exponent in (2, 3, 5):
            tune_to(10 ** (exponent * 2 ** k) + 37, k)
            tuned_count += 1
        for t in (3, 5, 9):
            sharp_subsequence(k, t)
            sharp_count += 1
    print(f"Exact simple cycles: {grid_count} parameter-grid, {tuned_count} prescribed cutoffs, "
          f"{sharp_count} second-order; 2 <= k <= 7")


if __name__ == "__main__":
    main()
