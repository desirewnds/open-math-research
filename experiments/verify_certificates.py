"""Check original-graph certificates using integer arithmetic, independent of the search."""
import base64
import json
from math import isqrt
from pathlib import Path
import sys
import zlib


def valid_edge(a, u, v):
    # Either endpoint may be the sum when 1 is an allowed factor.
    for s, product in ((u, v), (v, u)):
        delta = s * s - 4 * product
        if delta <= 0:
            continue
        root = isqrt(delta)
        if root * root == delta and (s - root) % 2 == 0 and (s - root) // 2 >= a:
            return True
    return False


def check(record):
    a, n = record["a"], record["N"]
    bits = zlib.decompress(base64.b64decode(record["lower_bits_zlib_base64"], validate=True))
    if len(bits) != (n - 1 + 7) // 8:
        raise ValueError("colouring has incorrect length")

    def colour(vertex):
        bit = vertex - 1
        return (bits[bit // 8] >> (bit % 8)) & 1

    checked = 0
    # The first factor x must satisfy x(x+1) <= n-1. Enumerate every larger y
    # with xy <= n-1 and separately enforce the sum cutoff.
    x = a
    while x * (x + 1) < n:
        for y in range(x + 1, (n - 1) // x + 1):
            if x + y < n:
                if colour(x + y) == colour(x * y):
                    raise ValueError(f"lower colouring fails on {(a, n, x, y)}")
                checked += 1
        x += 1
    cycle = record["odd_cycle"]
    if len(cycle) % 2 != 1 or not all(1 <= v <= n for v in cycle):
        raise ValueError("invalid odd closed walk")
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        if not valid_edge(a, u, v):
            raise ValueError(f"invalid obstruction edge {(a, n, u, v)}")
    if n % (a * a) != 0:
        raise ValueError("square divisibility fails")
    return checked


if __name__ == "__main__":
    records = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    cases = [r["a"] for r in records]
    if len(set(cases)) != len(cases) or not set(range(1, 32)).issubset(cases):
        raise ValueError("missing base case or duplicate record")
    total = sum(check(r) for r in records)
    print(f"PASS: {len(cases)} exact thresholds; {total} admissible factor pairs below cutoffs")
    print(f"PASS: {len(cases)} odd-cycle witnesses at cutoffs; all a=1..31 present")

