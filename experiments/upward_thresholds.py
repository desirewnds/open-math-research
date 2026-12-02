"""Exact first all-upward tail and least vertex in the infinite sum component.

For each a >= 4 a uniform witness proves the finite endpoint of the scan.
Run with Python 3; no third-party modules or downloaded data are needed.
"""

import argparse
import csv
from math import gcd, isqrt
import sys


def certified_tail(a):
    """Return p and a cutoff such that every sum from that cutoff has an upward edge."""
    best = None
    p = 1
    while True:
        h = (a + p - 1) // p
        if h < p * (2 * p + 2):
            break
        cutoff = (2 * p + 1) * (h + p - 1) + 1
        if best is None or cutoff < best[1]:
            best = (p, cutoff)
        p += 1
    return best


def upward_witness(a, p, s):
    """Return strict equal-product factor pairs at sums s and a larger sum.

    This needs s >= (2p+1)(ceil(a/p)+p-1)+1 and ceil(a/p) >= p(2p+2).
    """
    h = (a + p - 1) // p
    t = h + (s - h) % p
    v = (s - (2 * p + 1) * t) // p
    if p * v == t:
        t += p
        v -= 2 * p + 1
    inner = sorted(((p + 1) * t, p * (t + v)))
    outer = (p * t, (p + 1) * (t + v))
    assert a <= inner[0] < inner[1] and a <= outer[0] < outer[1]
    assert sum(inner) == s and sum(outer) == s + v
    assert v > 0 and inner[0] * inner[1] == outer[0] * outer[1]
    return inner, outer


def window_edges(a, width):
    """Yield each possible increasing edge with its smaller sum 2a+d, 0 <= d <= width.

    Sort the outer factor pair; after extracting a gcd any edge comes from
    (pt,(p+u)(t+v)) versus (p(t+v),(p+u)t). Transpose if necessary to
    arrange u <= v. Removing gcd(p,u) preserves that order. Repetitions are harmless.
    """
    max_jump = width * width // (4 * a)
    for u in range(1, isqrt(max_jump) + 1):
        for v in range(u, max_jump // u + 1):
            jump = u * v
            first_p = max(1, (a * u + width - 1) // width)
            for p in range(first_p, width // v + 1):
                if gcd(p, u) != 1:
                    continue
                first_t = (a + p - 1) // p
                step = 2 * p + u
                last_t = (2 * a + width - p * v) // step
                start = step * first_t + p * v - 2 * a
                for t in range(first_t, last_t + 1):
                    if p * v != t * u:
                        yield start + (t - first_t) * step, jump


def one_ratio_cover(a, bound):
    """Mark rigorous upward witnesses of step v with u=1 by slicing residue classes.

    Only the largest remaining hole is needed. Limit all later work to its index.
    """
    seen = bytearray(bound + 1)
    last = bound
    p = max(1, a // bound)
    while p <= last:
        first_t = (a + p - 1) // p
        last_t = (2 * a + last - p) // (2 * p + 1)
        for t in range(first_t, last_t + 1):
            offset = (2 * p + 1) * t + p - 2 * a
            if t % p:
                count = (last - offset) // p + 1
                seen[offset:last + 1:p] = b"\x01" * count
            else:
                # The degenerate inner pair has p*v=t for exactly one v.
                skip = offset + t - p
                stop = min(skip, last + 1)
                count = (stop - 1 - offset) // p + 1
                seen[offset:stop:p] = b"\x01" * count
                start = skip + p
                if start <= last:
                    count = (last - start) // p + 1
                    seen[start:last + 1:p] = b"\x01" * count
        while last and seen[last]:
            last -= 1
        p += 1
    return last


def find(roots, i):
    while roots[i] >= 0:
        if roots[roots[i]] >= 0:
            roots[i] = roots[roots[i]]
        i = roots[i]
    return i


def join(roots, x, y):
    x, y = find(roots, x), find(roots, y)
    if x == y:
        return
    if roots[x] > roots[y]:
        x, y = y, x
    roots[x] += roots[y]
    roots[y] = x


def exact_thresholds(a):
    p, cutoff = certified_tail(a)
    # The progression proof handles all larger integers. For the finite prefix
    # one successful u=1 witness is sufficient to move the certified tail down.
    last_uncovered = one_ratio_cover(a, cutoff - 2 * a - 1)
    boundary = last_uncovered + 1
    marked = bytearray(boundary)
    roots = [-1] * (boundary + 1)
    for offset, jump in window_edges(a, last_uncovered):
        marked[offset] = 1
        join(roots, offset, min(boundary, offset + jump))
    last_dead = marked.rfind(0)
    tail = find(roots, boundary)
    minimum = next(i for i in range(1, boundary + 1) if find(roots, i) == tail)
    return p, cutoff - 2 * a, boundary, last_dead + 1, minimum


def direct_small(a, cutoff):
    """Independent complete product grouping at small a, including all other factorizations."""
    width = cutoff - 2 * a
    cap = (cutoff - 1) ** 2 // 4
    buckets = {}
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, cap // x + 1):
            buckets.setdefault(x * y, []).append(x + y)
    seen = bytearray(width)
    roots = [-1] * (width + 1)
    for sums in buckets.values():
        top = min(max(sums) - 2 * a, width)
        for s in sums:
            x = s - 2 * a
            if x < top:
                seen[x] = 1
                join(roots, x, top)
    tail = find(roots, width)
    minimum = next(i for i in range(1, width + 1) if find(roots, i) == tail)
    return seen.rfind(0) + 1, minimum


def has_upward_edge(a, s):
    """Independent single-vertex check via two differences of squares.

    For jump j, let t and w be the inner and outer factor gaps. Then
    (w-t)(w+t)=j(2s+j). Enumerating divisors reconstructs both factor pairs.
    """
    width = s - 2 * a
    for j in range(1, width * width // (4 * a) + 1):
        z = j * (2 * s + j)
        for b in range(1, isqrt(z) + 1):
            if z % b:
                continue
            d = z // b
            if (d - b) % 2:
                continue
            t, w = (d - b) // 2, (d + b) // 2
            if not t or (s - t) % 2 or (s + j - w) % 2:
                continue
            if (s - t) // 2 >= a and (s + j - w) // 2 >= a:
                return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int)
    parser.add_argument("--check-through", type=int, default=0,
                        help="also cross-check every a=4..limit by direct product grouping")
    parser.add_argument("--check-last", action="store_true",
                        help="independently check the last hole and the following vertex")
    args = parser.parse_args()
    if any(a < 4 for a in args.parameters):
        parser.error("parameters must be at least 4")
    for a in range(4, args.check_through + 1):
        p, cutoff, _, f, m = exact_thresholds(a)
        assert (f, m) == direct_small(a, 2 * a + cutoff), a
        for s in range(2 * a + cutoff, 2 * a + cutoff + 3 * p + 2):
            upward_witness(a, p, s)
    if args.check_through >= 4:
        print(f"PASS: complete product comparison for 4 <= a <= {args.check_through}", file=sys.stderr)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["a", "p", "explicit_tail_offset", "sieved_tail_offset",
                     "all_upward_offset", "tail_minimum_offset", "forcing_threshold_if_a_ge_32"])
    for a in args.parameters:
        p, cutoff, boundary, f, m = exact_thresholds(a)
        if args.check_last:
            assert not has_upward_edge(a, 2 * a + f - 1), a
            assert has_upward_edge(a, 2 * a + f), a
        writer.writerow([a, p, cutoff, boundary, f, m, a * a * (a + m - 1) if a >= 32 else ""])


if __name__ == "__main__":
    main()
