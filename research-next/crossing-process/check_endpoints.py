"""Cross-check shifted physical pairs and their marks against exact divisor endpoints."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys


research = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(research / "crossing-layers"))
sys.path.insert(0, str(research / "witness-lifetimes"))
from check_layers import by_graph, sum_limit
from check_lifetimes import by_endpoint, outside_divisors


def inner_factors(key):
    product, s = key
    diff = isqrt(s * s - 4 * product)
    assert diff > 0 and diff * diff == s * s - 4 * product
    return (s - diff) // 2, (s + diff) // 2


def mark(key, outer):
    x, y = inner_factors(key)
    return min(outer // gcd(outer, x), outer // gcd(outer, y))


def direct_rows(begin, end, b, c, width):
    rows = defaultdict(dict)
    for n, s, product, r, _ in by_graph(begin, end, b, c, width):
        key = product, s
        rows[n][key] = min(rows[n].get(key, n + r), n + r)
    return rows


def cap(n, b, c, w):
    return min(sum_limit(n, b, c, w), (b + 1) * n + c - 1)


def check_block(begin, length, b, c, widths, shifts, left_band, right_band):
    w1, w2 = widths
    lo = begin + min(min(j1, j2) for j1, j2 in shifts)
    hi = begin + length + max(max(j1, j2) for j1, j2 in shifts)
    graph = direct_rows(lo, hi, b, c, max(widths))
    catalogue = by_endpoint(lo, hi, b, c, max(widths))
    divisors = {key: outside_divisors(*inner_factors(key)) for key in catalogue}
    endpoint_rows = defaultdict(dict)
    for key, (_, _, terminal) in catalogue.items():
        product, s = key
        for n in range(lo, min(terminal + 1, hi)):
            if s > cap(n, b, c, max(widths)):
                continue
            outer = next(A for A in divisors[key]
                         if A >= n and A + product // A >= (b + 1) * n + c)
            endpoint_rows[n][key] = outer
    assert all(graph[n] == endpoint_rows[n] for n in range(lo, hi))

    def selected(rows, n, ceiling, band):
        return {key: mark(key, A) for key, A in rows[n].items()
                if key[1] <= ceiling and band[0] <= mark(key, A) <= band[1]}

    stats = defaultdict(lambda: [0, 0, 0, 0])
    digest = sha256()
    for a in range(begin, begin + length):
        for j1, j2 in shifts:
            n1, n2 = a + j1, a + j2
            c1, c2 = cap(n1, b, c, w1), cap(n2, b, c, w2)
            for name, band1, band2 in (("all", (1, hi), (1, hi)),
                                       ("marked", left_band, right_band)):
                left = selected(graph, n1, c1, band1)
                right = selected(graph, n2, c2, band2)
                observed_same = left.keys() & right.keys()
                observed_distinct = {(k1, k2) for k1 in left for k2 in right if k1 != k2}
                left_end = selected(endpoint_rows, n1, c1, band1)
                right_end = selected(endpoint_rows, n2, c2, band2)
                assert left == left_end and right == right_end
                # The common-pair cutoff uses only the later terminal requirement
                # and the smaller of the two exact upper sums.
                common = set()
                for key, (_, _, terminal) in catalogue.items():
                    if terminal < max(n1, n2) or key[1] > min(c1, c2):
                        continue
                    m1 = mark(key, endpoint_rows[n1][key])
                    m2 = mark(key, endpoint_rows[n2][key])
                    if band1[0] <= m1 <= band1[1] and band2[0] <= m2 <= band2[1]:
                        common.add(key)
                assert common == observed_same
                assert len(left_end) * len(right_end) - len(common) == len(observed_distinct)
                bounded = {(k1, k2) for k1, k2 in observed_distinct
                           if left[k1] * right[k2] <= isqrt(begin)}
                cross = sum(m1 * m2 <= isqrt(begin)
                            for m1 in left_end.values() for m2 in right_end.values())
                cross -= sum(left_end[key] * right_end[key] <= isqrt(begin) for key in common)
                assert len(bounded) == cross
                line = (len(observed_same), len(observed_distinct), cross,
                        sum(left[key] != right[key] for key in observed_same))
                total = stats[j1, j2, name]
                for i, value in enumerate(line):
                    total[i] += value
                digest.update(f"{a} {j1} {j2} {name} {line}\n".encode())
                if begin == 59:
                    sample = {(1, 2, "all"): (1, 71), (1, 3, "all"): (0, 72),
                              (1, 2, "marked"): (1, 7), (1, 3, "marked"): (0, 12)}
                    assert line[:2] == sample[j1, j2, name]
                    if j2 == 2:
                        assert common == {(7560, 174)}
                        assert (left[7560, 174], right[7560, 174]) == (2, 3)
    print(f"b={b} c={c} a=[{begin},{begin+length}) widths={w1},{w2} "
          f"bands={left_band},{right_band} shifts={shifts} "
          f"physical_catalogue={len(catalogue)} sha256={digest.hexdigest()}")
    for shifts_and_name, values in stats.items():
        print(f"  {shifts_and_name}: shared={values[0]} distinct={values[1]} "
              f"distinct_under_product_cutoff={values[2]} changed_common_marks={values[3]}")
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The checks require Python assertions.")
    cases = (
        (59, 1, 2, 0, (Fraction(5), Fraction(5)), ((1, 2), (1, 3)), (2, 2), (3, 3)),
        (1024, 104, 2, 0, (Fraction(9), Fraction(7)), ((-1, 1), (1, 2)), (2, 10), (3, 12)),
        (4096, 96, 3, 1, (Fraction(13), Fraction(11)), ((-2, 1), (1, 3)), (2, 11), (4, 19)),
        (8192, 64, 5, 30, (Fraction(16), Fraction(12)), ((-1, 1), (1, 4)), (2, 15), (3, 23)),
    )
    checks = [check_block(*case) for case in cases]
    for group in ("all", "marked"):
        totals = [sum(row[i] for stats in checks for keys, row in stats.items() if keys[2] == group)
                  for i in range(4)]
        print(f"total {group} shared={totals[0]} distinct={totals[1]} "
              f"distinct_under_product_cutoff={totals[2]} changed_common_marks={totals[3]}")
