"""Independent, standard-library check of the ordinary sum-product graph near S(a).

Run with Python 3. Examples: python verify_critical_windows.py 32 53 54
"""

import argparse
from collections import defaultdict, deque
from math import isqrt


def tail_minimum_and_distance(a):
    """Collapse all sums >= H. Every edge with a smaller sum uses P <= (H-1)^2/4."""
    h = 6 * a + 30
    cap = (h - 1) ** 2 // 4
    sums = defaultdict(set)
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, cap // x + 1):
            sums[x * y].add(min(h, x + y))
    graph = defaultdict(set)
    for vertices in sums.values():
        for s in vertices:
            graph[s].update(vertices - {s})
    distance = {h: 0}
    queue = deque([h])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    m = min(distance)
    return m, distance[m]


def ordinary_graph(a, cap):
    graph = defaultdict(list)
    for s in range(2 * a + 1, a + cap // a + 1):
        for x in range(a, (s - 1) // 2 + 1):
            p = x * (s - x)
            if p > cap:
                break
            graph[s].append(p)
            graph[p].append(s)
    return graph


def first_nonbipartite(graph, cap):
    """Reveal all edges at their larger endpoint, which is their product."""
    parent = [-1] * (cap + 1)
    parity = bytearray(cap + 1)

    def find(x):
        if parent[x] < 0:
            return x, 0
        root, bit = find(parent[x])
        parity[x] ^= bit
        parent[x] = root
        return root, parity[x]

    for product in range(1, cap + 1):
        for s in graph.get(product, ()):
            if s >= product:
                continue
            u, left = find(s)
            v, right = find(product)
            if u == v:
                if left == right:
                    return product
            else:
                if parent[u] > parent[v]:
                    u, v = v, u
                parent[u] += parent[v]
                parent[v] = u
                parity[v] = left ^ right ^ 1
    raise ValueError("no odd cycle found below the cutoff")


def odd_walks_at(graph, n, start):
    """Shortest odd closed walks rooted at start, using the parity double cover."""
    origin = 2 * start
    target = origin + 1
    depth = {origin: 0}
    ways = {origin: 1}
    queue = deque([origin])
    while queue:
        state = queue.popleft()
        d = depth[state]
        if target in depth and d >= depth[target]:
            break
        u, parity = divmod(state, 2)
        for v in graph[u]:
            if v > n:
                continue
            nxt = 2 * v + 1 - parity
            if nxt not in depth:
                depth[nxt] = d + 1
                ways[nxt] = ways[state]
                queue.append(nxt)
            elif depth[nxt] == d + 1:
                ways[nxt] += ways[state]
    if target not in depth or ways[target] % 2:
        raise ValueError("no orientation-paired shortest odd walks")
    return depth[target], ways[target] // 2


def residual_paths(graph, m, excluded):
    """Check all components for bipartiteness and count simple shortest paths from m."""
    colour = {}
    depth = {m: 0}
    ways = {m: 1}

    def visit(start):
        colour[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v in excluded:
                    continue
                if v not in colour:
                    colour[v] = 1 - colour[u]
                    queue.append(v)
                    if start == m:
                        depth[v] = depth[u] + 1
                        ways[v] = ways[u]
                elif colour[v] == colour[u]:
                    raise ValueError("odd cycle in the residual graph")
                elif start == m and depth[v] == depth[u] + 1:
                    ways[v] += ways[u]

    visit(m)
    for u in graph:
        if u not in excluded and u not in colour:
            visit(u)
    return depth, ways


def packing_number(graph, m, gates):
    """Augment integral unit flows from m to a new sink adjacent to every R_i."""
    sink = 0
    excluded = set(gates)
    terminals = set(gates.values())
    active_flow = set()
    value = 0
    while True:
        prev = {m: None}
        queue = deque([m])
        while queue and sink not in prev:
            u = queue.popleft()
            if u in terminals and (u, sink) not in active_flow:
                prev[sink] = u
                break
            for v in graph[u]:
                if v not in excluded and v not in prev and (u, v) not in active_flow:
                    prev[v] = u
                    queue.append(v)
        if sink not in prev:
            cut = sum(v not in prev and v not in excluded for u in prev for v in graph[u])
            cut += len(terminals.intersection(prev))
            if cut != value:
                raise ValueError("residual cut and integral packing disagree")
            return value
        v = sink
        while v != m:
            u = prev[v]
            if (v, u) in active_flow:
                active_flow.remove((v, u))
            else:
                active_flow.add((u, v))
            v = u
        value += 1


def verify_parameter(a):
    m, length = tail_minimum_and_distance(a)
    d = m - 2 * a
    first = a * a * (m - a - 1)
    v = a * (m - a)
    last = first + a * a - 1
    all_edges = ordinary_graph(a, last)
    if first_nonbipartite(all_edges, last) != first:
        raise ValueError("first ordinary obstruction differs from projected threshold")
    cutoffs = {first, last}
    second = first + a * (d - 1)
    if second <= last:
        cutoffs.update((second - 1, second))
    for n in sorted(cutoffs):
        graph = {u: [w for w in nbrs if w <= n] for u, nbrs in all_edges.items() if u <= n}
        gates = {}
        for i in range((d + 1) // 2):
            excess = i * (d - i)
            middle = v + excess
            terminal = first + a * excess
            if terminal > n:
                break
            if sorted(graph[middle]) != [m, terminal]:
                raise ValueError("incorrect degree-two branch")
            gates[middle] = terminal
        depth, paths = residual_paths(graph, m, set(gates))
        # At the first cutoff every odd cycle visits its new vertex. Throughout the
        # larger window, the checked residual bipartition and degree-two branches
        # give a bipartition after deleting m, so every odd cycle visits m.
        girth, number = odd_walks_at(graph, n, n if n == first else m)
        branches = []
        for middle, terminal in gates.items():
            branch_length = depth.get(terminal)
            if branch_length is not None and branch_length % 2 != 1:
                raise ValueError("reachable terminal has the wrong colour")
            branches.append((middle, terminal, branch_length, paths.get(terminal, 0)))
        finite = [b for b in branches if b[2] is not None]
        shortest = min(b[2] for b in finite)
        if (shortest + 2, sum(b[3] for b in finite if b[2] == shortest)) != (girth, number):
            raise ValueError("residual path counts and parity cover disagree")
        packing = packing_number(graph, m, gates)
        print(f"a={a} m={m} L={length} M={first} N={n} "
              f"odd_girth={girth} shortest_odd_cycles={number} min_bad_pairs={packing}")
        for middle, terminal, steps, count in branches:
            distance = str(steps) if steps is not None else "unreachable"
            print(f"  P={middle} R={terminal} residual_distance={distance} shortest_paths={count}")


def verify_explicit_cycle():
    """The second active branch already supports a 31-cycle at its first cutoff."""
    a = 54
    n = 225774
    vertices = [
        132, 4320, 134, 4480, 136, 4620, 139, 4698, 141, 4914,
        145, 5184, 150, 5544, 155, 5994, 165, 6696, 178, 7896,
        197, 9612, 232, 13392, 302, 22680, 474, 53144, 1005, 225774, 4235,
    ]
    if len(vertices) != 31 or len(set(vertices)) != 31 or 4212 in vertices:
        raise ValueError("cycle must be simple and avoid the original middle vertex")
    for left, right in zip(vertices, vertices[1:] + vertices[:1]):
        s, p = sorted((left, right))
        disc = s * s - 4 * p
        if not 0 < s < p <= n or disc <= 0:
            raise ValueError("edge is outside the ordinary graph")
        delta = isqrt(disc)
        x, rem = divmod(s - delta, 2)
        if delta * delta != disc or rem or x < a or x * (s - x) != p:
            raise ValueError("edge lacks a strictly admissible factor pair")
    print("Checked explicit 31-cycle for a=54 at N=225774 avoiding v=4212.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=int, nargs="*", default=[32, 53, 54])
    args = parser.parse_args()
    for a in args.parameters:
        if a < 32:
            parser.error("each parameter must be at least 32")
        verify_parameter(a)
    verify_explicit_cycle()


if __name__ == "__main__":
    main()
