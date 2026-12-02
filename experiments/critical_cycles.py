"""Odd girth and number of shortest odd cycles at exact sum-product thresholds."""

import argparse
from collections import deque
import csv
from math import isqrt
import sys

from upward_thresholds import exact_thresholds


def product_neighbours(a, vertex):
    """Every genuine representation of vertex as product has one smaller divisor."""
    for x in range(a, isqrt(vertex) + 1):
        y, r = divmod(vertex, x)
        if r == 0 and x < y:
            yield x + y


def neighbours(a, cutoff, vertex, cap):
    if vertex <= cap:
        for x in range(a, (vertex - 1) // 2 + 1):
            y = vertex - x
            product = x * y
            if product > cutoff:
                break
            yield product
    yield from product_neighbours(a, vertex)


def critical(a):
    offset = exact_thresholds(a)[-1]
    m = 2 * a + offset
    k = m - a - 1
    cutoff = a * a * k
    v = a * (k + 1)
    targets = set(product_neighbours(a, cutoff)) - {v}
    if not targets or set(neighbours(a, cutoff, v, v)) != {m, cutoff}:
        raise ValueError("critical neighbourhood disagrees with theorem")
    # The residual graph is bipartite. Count oriented shortest paths from m to
    # the nearest target. Each unoriented shortest odd cycle has exactly one.
    depth = {m: 0}
    count = {m: 1}
    queue = deque([m])
    distance = None
    while queue:
        u = queue.popleft()
        du = depth[u]
        if distance is not None and du >= distance:
            break
        for w in neighbours(a, cutoff, u, v):
            if w == cutoff or w == v:
                continue
            if w not in depth:
                depth[w] = du + 1
                count[w] = count[u]
                queue.append(w)
            elif depth[w] == du + 1:
                count[w] += count[u]
            if w in targets:
                distance = du + 1
    if distance is None or distance % 2:
        raise ValueError("missing even residual path")
    nearest = sorted(w for w in targets if depth.get(w) == distance)
    return (m, v, cutoff, distance + 3, sum(count[w] for w in nearest),
            len(targets), ";".join(map(str, nearest)))


def independent_counts(a, cap, m, v):
    """Ordinary graph construction, with the top vertex deleted. The remaining
    bipartite graph lets us count each unoriented odd cycle through the top by
    the unique unordered pair of its two top neighbours."""
    adjacency = {}
    top_neighbours = []
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, min(cap // x, cap - x) + 1):
            s, p = x + y, x * y
            if p == cap:
                top_neighbours.append(s)
            else:
                adjacency.setdefault(s, []).append(p)
                adjacency.setdefault(p, []).append(s)
    if max(top_neighbours) != v or adjacency.get(v) != [m]:
        raise ValueError("unexpected degree at the middle of the forced segment")
    # Deleting just the edge from v to cap must leave a bipartite graph.
    # Seeding every remaining neighbour of cap with 1 assigns cap colour 0.
    colour = {w: 1 for w in top_neighbours if w != v}
    todo = deque(colour)
    def propagate():
        while todo:
            u = todo.popleft()
            for w in adjacency.get(u, ()):
                if w not in colour:
                    colour[w] = 1 - colour[u]
                    todo.append(w)
                elif colour[w] == colour[u]:
                    raise ValueError("odd cycle avoiding the claimed common edge")
    propagate()
    if colour.get(v) != 0 or colour.get(m) != 1:
        raise ValueError("forced segment does not give the predicted conflict")
    for u in adjacency:
        if u not in colour:
            colour[u] = 0
            todo.append(u)
            propagate()
    best, ways = None, 0
    for i, source in enumerate(top_neighbours):
        targets = set(top_neighbours[i + 1:])
        if not targets:
            continue
        distance = {source: 0}
        count = {source: 1}
        todo = deque([source])
        while todo:
            u = todo.popleft()
            d = distance[u]
            if best is not None and d + 2 >= best:
                continue
            for w in adjacency.get(u, ()):
                if w not in distance:
                    distance[w] = d + 1
                    count[w] = count[u]
                    todo.append(w)
                elif distance[w] == d + 1:
                    count[w] += count[u]
        for w in targets:
            d = distance.get(w)
            if d is None or d % 2 == 0:
                continue
            g = d + 2
            if best is None or g < best:
                best, ways = g, count[w]
            elif g == best:
                ways += count[w]
    return best, ways


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="+", type=int)
    parser.add_argument("--independent-through", type=int, default=0)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["a","m","v","threshold","odd_girth","shortest_odd_cycles",
                     "top_neighbours_other_than_v","nearest_other_neighbours"])
    for a in args.parameters:
        if a < 32:
            parser.error("the structural theorem assumes a >= 32")
        row = critical(a)
        if a <= args.independent_through:
            expected = independent_counts(a, row[2], row[0], row[1])
            if expected != row[3:5]:
                raise ValueError((a, expected, row))
        writer.writerow([a, *row])


if __name__ == "__main__":
    main()
