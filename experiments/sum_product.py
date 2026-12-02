"""Exact experiments for the two-colour Hindman--Phulara threshold (Python 3)."""

import argparse
import base64
from collections import deque
import json
from math import isqrt
from pathlib import Path
import zlib


# Table 3 of Hindman and Phulara, J. Combin. 4 (2013), 81–93.
# Each suggested cutoff in this list is independently tested on both sides.
SMALL_CUTOFFS = [
    8, 24, 54, 128, 250, 432, 686, 1024, 1377, 1800, 2662, 3168,
    3887, 4312, 5625, 6912, 8959, 9720, 11552, 12400, 14553, 16456,
    20102, 21312, 26875, 28392, 29889, 32928, 38686, 40500, 48050,
]


class Components:
    def __init__(self, order):
        self.parent = list(range(order))
        self.size = [1] * order

    def root(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, left, right):
        a, b = self.root(left), self.root(right)
        if a == b:
            return
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.size[a] += self.size[b]


def first_sum_in_tail_component(a):
    """Collapse sums >= H to H. Every product touching a smaller sum is <= cap."""
    high = 6 * a + 30
    cap = (high - 1) ** 2 // 4
    components = Components(high + 1)
    first = {}
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, cap // x + 1):
            s = min(x + y, high)
            representative = first.setdefault(x * y, s)
            if representative != s:
                components.join(representative, s)
    tail = components.root(high)
    return next(s for s in range(2 * a + 1, high + 1) if components.root(s) == tail)


def sum_product_edges(a, n):
    for x in range(a, isqrt(n) + 1):
        for y in range(x + 1, min(n // x, n - x) + 1):
            yield x + y, x * y


def decide(a, n):
    """BFS on the original graph. Return a colouring or a cyclic list of odd length."""
    adjacency = [[] for _ in range(n + 1)]
    for s, product in sum_product_edges(a, n):
        adjacency[s].append(product)
        adjacency[product].append(s)
    parent = [-1] * (n + 1)
    colour = bytearray([2]) * (n + 1)
    for seed in range(1, n + 1):
        if colour[seed] != 2:
            continue
        colour[seed] = 0
        queue = deque([seed])
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if colour[v] == 2:
                    colour[v] = 1 - colour[u]
                    parent[v] = u
                    queue.append(v)
                elif colour[v] == colour[u]:
                    left = []
                    w = u
                    while w != -1:
                        left.append(w)
                        w = parent[w]
                    ancestors = set(left)
                    right = []
                    w = v
                    while w not in ancestors:
                        right.append(w)
                        w = parent[w]
                    return None, left[:left.index(w) + 1] + right[::-1]
    return colour, None


def certificate(a, n):
    lower, _ = decide(a, n - 1)
    _, odd_cycle = decide(a, n)
    if lower is None or odd_cycle is None:
        raise ValueError(f"Original graph disagrees at a={a}, N={n}")
    bits = bytearray((n - 1 + 7) // 8)
    for i in range(1, n):
        bits[(i - 1) // 8] |= lower[i] << ((i - 1) % 8)
    return {"a": a, "N": n, "odd_cycle": odd_cycle,
            "lower_bits_zlib_base64": base64.b64encode(zlib.compress(bits, 9)).decode("ascii")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--tail-through", type=int, default=150)
    parser.add_argument("--extra", nargs="*", type=int, default=[])
    parser.add_argument("--extra-certificates", nargs="*", type=int, default=[])
    args = parser.parse_args()
    if args.certificates:
        records = [certificate(a, n) for a, n in enumerate(SMALL_CUTOFFS, 1)]
        for a in args.extra_certificates:
            if a < 32:
                parser.error("use a >= 32 for extra certificates")
            m = first_sum_in_tail_component(a)
            records.append(certificate(a, a * a * (m - a - 1)))
        args.certificates.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    print("a,minimum_sum_in_tail_component,threshold")
    for a in sorted(set(range(32, args.tail_through + 1)) | set(args.extra)):
        if a < 32:
            parser.error("the component formula here starts at a=32")
        m = first_sum_in_tail_component(a)
        print(f"{a},{m},{a*a*(m-a-1)}")


if __name__ == "__main__":
    main()

