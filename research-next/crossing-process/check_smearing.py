"""Exact finite check of the injection in short-records.tex."""

from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def gap_test(a, s, b, c, numerator, denominator=1, strict=False):
    difference = denominator * s - numerator
    discriminant = 4 * denominator**2 * a * (b * a + c)
    if difference <= 0:
        return False
    if strict:
        return difference**2 > discriminant
    return difference**2 >= discriminant


def certificates(a, s, b, c):
    """Enumerate the inner difference first, then test outer divisors."""
    target = (b + 1) * a + c
    max_difference = isqrt(s * s - 4 * a * (b * a + c))
    for difference in range(1 if s % 2 else 2, max_difference + 1, 2):
        x, y = (s - difference) // 2, (s + difference) // 2
        if x < a:
            continue
        product = x * y
        u = a
        while 2 * u < target and u * (target - u) <= product:
            v, remainder = divmod(product, u)
            if remainder == 0 and u < v and u + v >= target:
                for inner in (x, y):
                    common = gcd(inner, u)
                    yield u // common, inner // common, u, v, x, y
            u += 1


def test_block(b, c, X, length, widths):
    cutoff = 2 * isqrt(isqrt(X))
    step_bound = isqrt(4 * b) + 2
    max_shift = max(widths) // (2 * step_bound)
    first = {a: first_crossing(a, b, c)
             for a in range(X, X + length + max_shift + 1)}
    values = {a: edge[0] for a, edge in first.items()}
    jumps = [a for a in range(X, X + length) if values[a] < values[a + 1]]

    @lru_cache(maxsize=None)
    def rows(a):
        result = sorted(certificates(a, values[a], b, c))
        _, (x0, y0), (u0, v0) = first[a]
        assert any((u, v, x, y) == (u0, v0, x0, y0)
                   for _, _, u, v, x, y in result)
        return result

    stats = Counter()
    for width in widths:
        shift = width // (2 * step_bound)
        # These fixed boxes and squared-norm sectors cover the certificates
        # in the specified finite examples. Membership is checked below.
        radius = 2 * (b + 1) * width + c
        sector = 8 * (b + 1)
        slopes = {
            (p, q)
            for p in range(1, cutoff + 1)
            for q in range(1, (b + 1) * p + 1)
            if gcd(p, q) == 1 and
            (q * q - b * p * p)**2 * X <= sector**2 * width * p**4
        }
        charges = defaultdict(set)
        selected = 0
        for d in jumps:
            s = values[d]
            if not gap_test(d, s, b, c, width) or gap_test(d, s, b, c, 2 * width):
                continue
            oriented = rows(d)
            p, q, u, v, x, y = oriented[0]
            if p > cutoff:
                continue
            selected += 1
            stats["ties"] += len({(r[2], r[3], r[4], r[5]) for r in oriented}) > 1
            stats["size_constraint"] += u == d
            stats["sum_constraint"] += u + v < (b + 1) * (d + 1) + c
            assert min(u, (u + v - c) // (b + 1)) == d
            assert (p, q) in slopes
            assert q * u == p * x or q * u == p * y
            for a in range(d - shift, d + 1):
                assert gap_test(a + shift, values[a + shift], b, c,
                                width, 2, strict=True)
                r, k = u - a, v - b * a
                assert abs(r) <= radius and abs(k) <= radius
                assert (a + r) % p == 0 and (b * a + k) % q == 0
                token = (p, q, r, k)
                assert token not in charges[a]
                charges[a].add(token)

        measured = 0
        for a, labels in charges.items():
            # This count starts from all slopes in the sector. Quotients
            # count all offset pairs, including repeats of a given slope.
            available = 0
            for p, q in slopes:
                first_count = (a + radius) // p - (a - radius - 1) // p
                second_count = (b * a + radius) // q - (b * a - radius - 1) // q
                available += first_count * second_count
            assert available >= len(labels)
            measured += len(labels)
            stats["shared_sites"] += len(labels) >= 2
        assert measured == (shift + 1) * selected
        stats["selected_shell_jumps"] += selected
        stats["individual_charges"] += measured
        if selected:
            stats["max_shift"] = max(stats["max_shift"], shift)

    print(f"b={b} c={c} X={X} length={length} cutoff={cutoff} widths={widths} "
          f"jumps={len(jumps)} selected={stats['selected_shell_jumps']} "
          f"charges={stats['individual_charges']} shared={stats['shared_sites']} "
          f"ties={stats['ties']} size={stats['size_constraint']} "
          f"sum={stats['sum_constraint']} max_shift={stats['max_shift']}")
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    totals = Counter()
    largest = 0
    for block in ((2, 0, 32768, 32768, (8, 10, 12)),
                  (3, 7, 24577, 3072, (8, 10, 12)),
                  (5, 30, 131071, 2048, (8, 12, 16)),
                  (8, 7, 16385, 4096, (12, 14, 16)),
                  (2, 0, 1048576, 4096, (12, 16, 20, 24))):
        result = test_block(*block)
        largest = max(largest, result["max_shift"])
        totals.update(result)
    assert largest >= 2 and totals["shared_sites"] > 0 and totals["ties"] > 0
    print(f"total selected={totals['selected_shell_jumps']} "
          f"charges={totals['individual_charges']} shared={totals['shared_sites']} "
          f"ties={totals['ties']} max_shift={largest}")
