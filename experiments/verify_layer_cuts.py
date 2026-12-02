"""Verify claimed empty cuts without the rectangle parameterization or a graph search."""

import argparse
import csv
from math import isqrt
from pathlib import Path


def has_equal_product(a, s, jump):
    # If the two factor pairs have differences inner and outer, subtract their
    # squared differences to get (outer-inner)*(outer+inner) = jump*(2*s+jump).
    delta = jump * (2 * s + jump)
    for left in range(1, isqrt(delta) + 1):
        if delta % left:
            continue
        right = delta // left
        if (left + right) % 2:
            continue
        inner = (right - left) // 2
        outer = (right + left) // 2
        if not inner or (s - inner) % 2 or (s + jump - outer) % 2:
            continue
        if s - inner >= 2 * a and s + jump - outer >= 2 * a:
            return True
    return False


def verify(record):
    a = int(record["a"])
    offset = int(record["last_empty_cut_offset"])
    cut = 2 * a + offset
    if a < 2 or offset < 0 or cut >= a * (a + 1):
        raise ValueError("cut outside the range of the colouring lemma")
    if int(record["threshold_lower"]) != a**2 * (a + offset):
        raise ValueError("incorrect lower endpoint")
    tested = 0
    # A crossing edge s -> s+j has a(s+j-a) <= product <= s²/4,
    # hence j <= (cut-2a)²/(4a), using 2a < s <= cut.
    for jump in range(1, offset**2 // (4 * a) + 1):
        for s in range(max(2 * a + 1, cut - jump + 1), cut + 1):
            tested += 1
            if has_equal_product(a, s, jump):
                raise ValueError(f"crossing at a={a}, cut={cut}, sums {s}, {s+jump}")
    return tested


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    with args.file.open(encoding="ascii", newline="") as data:
        rows = list(csv.DictReader(data))
    count = sum(verify(row) for row in rows)
    print(f"PASS: {len(rows)} empty cuts and endpoint lower bounds; {count} candidate pairs of sums")
