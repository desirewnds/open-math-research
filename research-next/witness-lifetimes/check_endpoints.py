"""Check the product cutoff, the record formula for the minimum, and strict jumps."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys

from check_lifetimes import last_parameter, physical_rows, root_floor, sum_limit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def factor_pairs(product):
    return [(x, product // x) for x in range(1, isqrt(product - 1) + 1)
            if product % x == 0]


def cutoff_checks():
    parameter_range = range(1, 41)
    counts = Counter()
    for b, c in ((2, 0), (2, 3), (3, 0), (5, 30), (8, 7), (9, 0)):
        targets = [(b + 1) * a + c for a in parameter_range]
        ceilings = [
            [0 for a in parameter_range],
            [24 for a in parameter_range],
            targets,
            [10 + 10 * (a // 4) for a in parameter_range],
            [24 if a == 1 else 23 for a in parameter_range],
            [33 + 4 * (a % 3) for a in parameter_range],
        ]
        for product in range(1, 601):
            pairs = factor_pairs(product)
            outer = [[(A, B) for A, B in pairs if A >= a and A + B >= H]
                     for a, H in zip(parameter_range, targets)]
            direct_end = max((a for a, choices in zip(parameter_range, outer)
                              if choices), default=0)
            assert isqrt(product) < parameter_range.stop
            assert [bool(choices) for choices in outer] == [a <= direct_end for a in parameter_range]
            counts["products"] += 1
            counts["multiple_outer_sites"] += sum(len(choices) > 1 for choices in outer)
            for x, y in pairs:
                D = last_parameter(x, y, b, c)
                assert D == direct_end
                s = x + y
                if D:
                    assert s * s > 4 * D * (b * D + c)
                for ceiling in ceilings:
                    direct = [a for a, H, U, choices in zip(parameter_range, targets, ceiling, outer)
                              if a <= x and s < H and s <= U and choices]
                    predicted = [a for a, H, U in zip(parameter_range, targets, ceiling)
                                 if a <= D and s < H and s <= U]
                    assert direct == predicted, (b, c, product, s, direct, predicted)
                    if direct and ceiling == sorted(ceiling):
                        assert direct == list(range(direct[0], D + 1))
                        # An outside pair available at the right endpoint works for all hit sites.
                        A, B = outer[D - 1][0]
                        assert all(a <= A < B and (b + 1) * a + c <= A + B for a in direct)
                    counts["window_tests"] += 1
                    counts["active_sites"] += len(direct)
    print("cutoff", " ".join(f"{key}={value}" for key, value in counts.items()))


def endpoint_examples():
    assert last_parameter(8, 16, 5, 30) == 2
    assert [a for a, U in ((1, 24), (2, 23)) if 24 < 6 * a + 30 and 24 <= U] == [1]
    assert last_parameter(4, 32, 5, 30) == 2
    assert [a for a in (1, 2) if 36 < 6 * a + 30] == [2]
    rows = physical_rows(10, 12, 2, 0, Fraction(1))
    assert rows[10] == {(210, 29)} and rows[11] == {(252, 32)}
    rows = physical_rows(60, 63, 2, 0, Fraction(5))
    key = (7560, 174)
    assert key in rows[60] & rows[61] and key not in rows[62]
    marks = []
    for a in (60, 61):
        A = min(A for A, B in factor_pairs(7560) if A >= a and A + B >= 3 * a)
        assert 84 + 90 <= sum_limit(a, 2, 0, Fraction(5))
        marks.append((A, min(A // gcd(A, x) for x in (84, 90))))
    assert marks == [(60, 2), (63, 3)] and last_parameter(84, 90, 2, 0) == 61
    print("strict target, decreasing ceiling, adjacent distinct witnesses, changing outer factor: pass")


def record_end(s, b, c):
    last = 0
    for x in range((s - 1) // 2, 0, -1):
        y = s - x
        # The product decreases in this order. Every outside pair surviving at D
        # has product at least D(bD+c), so later products cannot improve this record.
        if root_floor(x * y, b, c) <= last:
            break
        last = max(last, last_parameter(x, y, b, c))
    return last


def frontier_checks():
    @lru_cache(maxsize=None)
    def direct_minimum(a, b, c):
        crossing = first_crossing(a, b, c)
        return crossing[0] if crossing else None

    total = Counter()
    for b, c in ((2, 0), (2, 3), (3, 0), (5, 30), (8, 7)):
        begin, end = 32, 160
        sums = range(1, (b + 1) * (end - 1) + c)
        ends = {s: record_end(s, b, c) for s in sums}
        stats = Counter()
        digest = sha256()
        for a in range(begin, end):
            H = (b + 1) * a + c
            predicted = next((s for s in sums if s < H and ends[s] >= a), None)
            observed = direct_minimum(a, b, c)
            assert predicted == observed, (a, b, c, predicted, observed)
            stats["minima"] += 1
            if observed is None:
                stats["empty"] += 1
                digest.update(f"{a} empty\n".encode("ascii"))
                continue
            D = ends[observed]
            assert all(direct_minimum(j, b, c) == observed for j in range(a, D + 1))
            following = direct_minimum(D + 1, b, c)
            assert following is None or following > observed
            J = D - a + 1
            stats["exact_waits"] += 1
            stats["wait_gt_one"] += J > 1
            digest.update(f"{a} {observed} {D} {J}\n".encode("ascii"))
        total.update(stats)
        print(f"frontier b={b} c={c} a=[{begin},{end}) minima={stats['minima']} "
              f"empty={stats['empty']} exact_waits={stats['exact_waits']} "
              f"wait_gt_one={stats['wait_gt_one']} sha256={digest.hexdigest()}")
    print("frontier total", " ".join(f"{key}={value}" for key, value in total.items()))
    a, b, c = 32771, 5, 30
    values = [direct_minimum(j, b, c) for j in range(a - 1, a + 3)]
    assert values == [146572, 146577, 146577, 146585]
    assert record_end(values[1], b, c) == a + 1
    print(f"original target a=32770..32773 minima={values} E(146577)=32772")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer checks require assertions.")
    cutoff_checks()
    endpoint_examples()
    frontier_checks()
