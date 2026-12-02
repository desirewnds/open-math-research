"""Exact empty cuts in the equal-product sum graph of Hindman and Phulara."""

import argparse
import csv
from math import isqrt
import sys


def jumps_from_rectangles(a, width):
    """Maximum jump starting at each sum 2*a+d for 0 <= d <= width."""
    jumps = [0] * (width + 1)
    max_jump = width * width // (4 * a)
    for u in range(1, isqrt(max_jump) + 1):
        for v in range(u, max_jump // u + 1):
            # Exchanging (p,u) and (t,v) permits u <= v.
            first_p = max(1, (a * u + width - 1) // width)
            for p in range(first_p, width // v + 1):
                first_t = (a + p - 1) // p
                last_t = (2 * a + width - p * v) // (2 * p + u)
                for t in range(first_t, last_t + 1):
                    if p * v == t * u:
                        continue  # The inner factor pair must be strict.
                    offset = (2 * p + u) * t + p * v - 2 * a
                    jumps[offset] = max(jumps[offset], u * v)
    return jumps


def jumps_from_products(a, width):
    """Independent check by listing all products that can touch the window."""
    last_sum = 2 * a + width
    product_cap = last_sum**2 // 4
    sums = {}
    for x in range(a, isqrt(product_cap) + 1):
        for y in range(x + 1, product_cap // x + 1):
            sums.setdefault(x * y, []).append(x + y)
    jumps = [0] * (width + 1)
    for group in sums.values():
        largest = max(group)
        for s in group:
            if s <= last_sum:
                jumps[s - 2 * a] = max(jumps[s - 2 * a], largest - s)
    return jumps


def empty_cuts(jumps):
    farthest = 0
    for offset, jump in enumerate(jumps):
        farthest = max(farthest, offset + jump)
        if farthest == offset:
            yield offset


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=int, nargs="*")
    parser.add_argument("--scale", type=int, default=8,
                        help="scan offsets through floor(scale * sqrt(a))")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.scale < 1 or any(a < 32 for a in args.parameters):
        parser.error("use a positive scale and parameters a >= 32")
    if args.check:
        for a in range(32, 129):
            for width in (1, isqrt(4 * a), isqrt(16 * a), isqrt(64 * a) + 1):
                fast = jumps_from_rectangles(a, width)
                direct = jumps_from_products(a, width)
                if fast != direct:
                    raise ValueError(f"different jumps at a={a}, width={width}")
        print("PASS: 388 windows, all maximal jumps agree", file=sys.stderr)
    if args.parameters:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["a", "scan_width", "last_empty_cut_offset",
                         "empty_cut_count", "threshold_lower"])
        for a in args.parameters:
            # Each reported cut lies below H=6a+30.
            width = min(isqrt(args.scale**2 * a), 4 * a + 29)
            cuts = list(empty_cuts(jumps_from_rectangles(a, width)))
            lower = a**2 * (a + cuts[-1])
            writer.writerow([a, width, cuts[-1], len(cuts), lower])


if __name__ == "__main__":
    main()
