"""Compare physical intervals reconstructed from divisors with direct graph witnesses."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crossing-layers"))
from check_layers import by_graph, sum_limit


@lru_cache(maxsize=32768)
def factors(n):
    result = []
    trial = 2
    while trial * trial <= n:
        exponent = 0
        while n % trial == 0:
            exponent += 1
            n //= trial
        if exponent:
            result.append((trial, exponent))
        trial = 3 if trial == 2 else trial + 2
    if n > 1:
        result.append((n, 1))
    return tuple(result)


def outside_divisors(x, y):
    """Use the prime factors of both inner factors, including shared prime powers."""
    primes = dict(factors(x))
    for prime, exponent in factors(y):
        primes[prime] = primes.get(prime, 0) + exponent
    divisors = [1]
    for prime, exponent in primes.items():
        new = []
        power = 1
        for _ in range(exponent):
            power *= prime
            new.extend(d * power for d in divisors)
        divisors.extend(new)
    product = x * y
    return sorted(d for d in divisors if d * d < product)


def root_floor(product, b, c):
    return (isqrt(c * c + 4 * b * product) - c) // (2 * b)


def capacity(product, b, c, factor):
    return min(factor, max(0, factor + product // factor - c) // (b + 1))


def last_parameter(x, y, b, c):
    product = x * y
    divisors = outside_divisors(x, y)
    middle = bisect_right(divisors, root_floor(product, b, c))
    neighbors = divisors[max(0, middle - 1):middle + 1]
    return max((capacity(product, b, c, A) for A in neighbors), default=0)


def by_endpoint(begin, end, b, c, width):
    """Range over inner sums and differences once. Upper ceilings are inclusive."""
    caps = [min((b + 1) * a + c - 1, sum_limit(a, b, c, width))
            for a in range(begin, end)]
    first_sum = isqrt(4 * begin * (b * begin + c)) + 1
    intervals = {}
    for s in range(first_sum, caps[-1] + 1):
        start = begin + bisect_left(caps, s)
        max_difference = isqrt(2 * s * width.numerator // width.denominator)
        for diff in range(1 if s % 2 else 2, min(max_difference, s - 2) + 1, 2):
            x, y = (s - diff) // 2, (s + diff) // 2
            product = x * y
            # P >= a(ba+c) at any occupied a. This also bounds the true endpoint.
            if product < start * (b * start + c):
                continue
            last = last_parameter(x, y, b, c)
            if last >= start:
                assert (product, s) not in intervals
                intervals[product, s] = (start, min(last, end - 1), last)
    return intervals


def physical_rows(begin, end, b, c, width):
    rows = defaultdict(set)
    for a, s, product, r, k in by_graph(begin, end, b, c, width):
        rows[a].add((product, s))
    return rows


def test_block(begin, length, b, c, width, check_forest):
    end = begin + length
    intervals = by_endpoint(begin, end, b, c, width)
    rows = physical_rows(begin, end, b, c, width)
    expected = defaultdict(set)
    for key, (first, last, _) in intervals.items():
        for a in range(first, last + 1):
            expected[a].add(key)
    for a in range(begin, end):
        assert rows[a] == expected[a], (b, c, a, rows[a] ^ expected[a])
    joint = 0
    for lag in range(1, 9):
        for a in range(begin, end - lag):
            old_cap = min((b + 1) * a + c - 1, sum_limit(a, b, c, width))
            new_with_old_cap = {key for key in rows[a + lag] if key[1] <= old_cap}
            assert new_with_old_cap == rows[a] & rows[a + lag]
            joint += len(new_with_old_cap)
    true_runs = []
    for a in range(begin, end):
        if rows[a]:
            if true_runs and true_runs[-1][1] + 1 == a:
                true_runs[-1][1] = a
            else:
                true_runs.append([a, a])

    forest = []
    reconstructed = []
    right, champion = begin - 2, None
    for key in sorted(intervals, key=lambda k: (intervals[k][0], k)):
        left, last, _ = intervals[key]
        if left > right + 1:
            reconstructed.append([left, last])
            right, champion = last, key
        else:
            forest.append((champion, key))
            if last > right:
                right, champion = last, key
                reconstructed[-1][1] = last
    assert reconstructed == true_runs
    assert len(forest) == len(intervals) - len(true_runs)
    charges = 0
    if check_forest:
        step = max(1, int(width) // (isqrt(b) + 1))
        wide = physical_rows(begin - step, end, b, c, 5 * width)
        per_site = Counter()
        for i, j in forest:
            d = min(intervals[i][1], intervals[j][1])
            for a in range(d - step + 1, d + 1):
                assert i in wide[a] and j in wide[a]
                per_site[a] += 1
                charges += 1
        for a, edges in per_site.items():
            assert edges <= len(wide[a]) - 1
    digest = sha256()
    for (P, s), (left, right, D) in sorted(intervals.items()):
        digest.update(f"{P} {s} {left} {right} {D}\n".encode("ascii"))
    for left, right in true_runs:
        digest.update(f"run {left} {right}\n".encode("ascii"))
    incidences = sum(map(len, rows.values()))
    print(f"b={b} c={c} a=[{begin},{end}) w={width} pairs={len(intervals)} "
          f"incidences={incidences} runs={len(true_runs)} joint={joint} "
          f"forest_charges={charges} sha256={digest.hexdigest()}")
    return Counter(parameters=length, pairs=len(intervals), incidences=incidences,
                   runs=len(true_runs), common_incidents=joint, forest_charges=charges)


def main():
    cases = (
        (50, 128, 2, 0, Fraction(5), False),
        (256, 256, 2, 0, Fraction(3), True),
        (512, 256, 3, 4, Fraction(9, 2), True),
        (768, 256, 5, 30, Fraction(6), True),
        (1024, 192, 8, 1, Fraction(4), False),
        (384, 160, 12, 6, Fraction(11, 2), True),
        (2048, 256, 5, 30, Fraction(8), False),
        (32768, 128, 5, 30, Fraction(9, 2), False),
    )
    total = Counter()
    for args in cases:
        total.update(test_block(*args))
    assert total["pairs"] > total["runs"] and total["common_incidents"] > 0
    print("total", " ".join(f"{k}={v}" for k, v in total.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer checks require assertions.")
    main()
