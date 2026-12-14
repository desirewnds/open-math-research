"""Check canonical switches directly against graph factorization and check the integrals."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys


research = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(research / "crossing-layers"))
sys.path.insert(0, str(research / "witness-lifetimes"))
from check_layers import by_graph, sum_limit
from check_lifetimes import last_parameter


def inner(product, s):
    difference = isqrt(s * s - 4 * product)
    assert difference > 0 and difference * difference == s * s - 4 * product
    x, y = (s - difference) // 2, (s + difference) // 2
    assert x * y == product
    return x, y


def check_graph(b, c, begin, length, width):
    end = begin + length
    rows = defaultdict(dict)
    for n, s, product, r, _ in by_graph(begin, end + 1, b, c, width):
        key = product, s
        rows[n][key] = min(rows[n].get(key, n + r), n + r)
    found = {}
    reflected = {}
    placement_cases = 0
    raw_changed = 0
    seen = {}
    for n in range(begin, end):
        for key in rows[n].keys() & rows[n + 1].keys():
            old, new = rows[n][key], rows[n + 1][key]
            if old == new:
                continue
            product, s = key
            assert old == n and old < new
            found[n, product, s] = new
            assert key not in seen
            seen[key] = n
            x, y = inner(product, s)
            after = sorted(Fraction(i, new) for i in (x, y))
            before = sorted(Fraction(i, old) for i in (x, y))
            assert after == sorted(Fraction(b, 1) / z for z in before)
            raw_changed += min(z.denominator for z in before) != min(
                z.denominator for z in after)
            true_end = last_parameter(x, y, b, c)
            assert true_end == n + (new - n - c) // (b + 1)
            start = n
            while start > begin and key in rows[start - 1]:
                start -= 1
            stop = min(true_end, end)
            assert all(rows[i].get(key) == old for i in range(start, n + 1))
            assert all(rows[i].get(key) == new for i in range(n + 1, stop + 1))
            U, V = n - start + 1, stop - n
            for lag in range(U + V + 2):
                direct = sum(n < a + lag <= stop for a in range(start, n + 1))
                formula = max(0, U + V - lag) - max(0, U - lag) - max(0, V - lag)
                assert direct == formula
                placement_cases += 1
        ceiling = min(sum_limit(n, b, c, width), (b + 1) * n + c - 1)
        cap = (ceiling * ceiling - 1) // 4
        for k in range(b + 1 + c, cap // (b * n) - n + 1):
            product = b * n * (n + k)
            for s in range(isqrt(4 * product) + 1, ceiling + 1):
                disc = s * s - 4 * product
                diff = isqrt(disc)
                if diff * diff == disc and (s - diff) % 2 == 0 and (s - diff) // 2 >= n + 1:
                    reflected[n, product, s] = n + k
    assert found == reflected, (b, c, sorted(found.items() ^ reflected.items())[:4])
    digest = sha256()
    for row, factor in sorted(found.items()):
        digest.update(f"{row[0]} {row[1]} {row[2]} {factor}\n".encode())
    print(f"b={b} c={c} n=[{begin},{end}) width={width} switches={len(found)} "
          f"raw_changes={raw_changed} placement_tests={placement_cases} sha256={digest.hexdigest()}")
    return len(found), raw_changed, placement_cases


def check_local_weights():
    cases = 0
    for b in range(2, 65):
        if isqrt(b) ** 2 == b:
            continue
        actual = Counter()
        for p in range(b):
            for q in range(b):
                if gcd(gcd(p, q), b) == 1:
                    actual[gcd(q, b)] += gcd(q, b)
        expected = {1: 1}
        rem = b
        for prime in range(2, b + 1):
            if rem % prime:
                continue
            power = 0
            while rem % prime == 0:
                power += 1
                rem //= prime
            expected = {old * prime ** j: weight * (prime if j in (0, power) else prime - 1)
                        for old, weight in expected.items() for j in range(power + 1)}
        assert {d: Fraction(w, sum(actual.values())) for d, w in actual.items()} == {
            d: Fraction(w, sum(expected.values())) for d, w in expected.items()}
        cases += 1
    return cases


def check_finite_exception():
    """At this small center a single inner pair changes outside factors twice."""
    product, s = 2520, 101
    assert 45 * 56 == product and 45 + 56 == s
    actual = []
    for n in range(1, 46):
        if s >= 6 * n:
            continue
        factors = [u for u in range(n, isqrt(product) + 1) if product % u == 0
                   and u < product // u and u + product // u >= 6 * n]
        if factors:
            # A constant width of 30 already suffices; h(n)>1 here.
            assert (s - 30) ** 2 < 20 * n * n
            actual.append((n, min(factors)))
    assert actual == [(17, 18), (18, 18), (19, 20), (20, 20), (21, 21)]
    print("finite two-switch witness (P,s)=(2520,101):", actual)

    m, p = 10, 7
    for _ in range(12):
        n = p * p - 1
        A, B = n + 1, 2 * p * p + 1
        x, y = p * (m - 1), p * (m + 1)
        assert m * m - 2 * p * p == 2 and x * y == A * B
        assert (A * B) % n == 3 and n < x < y and x + y < 3 * n <= A + B
        assert {Fraction(x, A).denominator, Fraction(y, A).denominator} == {p}
        assert p * p > n and 8 * n * n < (x + y) ** 2 < 2 * (2 * n + 3) ** 2
        m, p = 3 * m + 4 * p, 2 * m + 3 * p
    print("Pell examples with both reduced denominators strictly above sqrt(n): 12")


def check_integral():
    steps = 512
    worst = 0.0
    tested = 0
    for b in (2, 3, 5, 12):
        k = 2 / (b + 1)
        lags = [0.0, 0.03, k / 2, k, (1 + k) / 2, 0.98, 1.0]
        measured = [0.0] * len(lags)
        for i in range(steps):
            root = (i + 0.5) / steps
            slack = 1 - root * root
            weight = 1.5 * slack / (steps * steps)
            for j in range(steps):
                x = slack * (j + 0.5) / steps
                U, V = slack - x, k * x
                for idx, r in enumerate(lags):
                    placement = max(0.0, min(0.0, V - r) - max(-U, -r))
                    measured[idx] += weight * placement
        for r, estimate in zip(lags, measured):
            theory = 2 * k / (5 * (1 - k)) * (
                max(0.0, 1 - r) ** 2.5 - max(0.0, 1 - r / k) ** 2.5)
            worst = max(worst, abs(estimate - theory))
            tested += 1
    assert worst < 0.00001, worst
    return steps, tested, worst


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The checks require Python assertions.")
    check_finite_exception()
    blocks = (
        (2, 0, 4096, 2100, Fraction(8)),
        (2, 1, 16384, 1100, Fraction(10)),
        (3, 0, 8192, 700, Fraction(14)),
        (5, 0, 32768, 500, Fraction(19)),
        (5, 30, 65536, 100, Fraction(79)),
        (8, 0, 65536, 220, Fraction(30)),
    )
    totals = [check_graph(*block) for block in blocks]
    weights = check_local_weights()
    steps, tested, error = check_integral()
    print(f"total blocks={len(blocks)} observations={sum(b[3] for b in blocks)} "
          f"switches={sum(v[0] for v in totals)} raw_changes={sum(v[1] for v in totals)} "
          f"placement_tests={sum(v[2] for v in totals)} primitive_weight_cases={weights} "
          f"integral_tests={tested} midpoint_grid={steps}x{steps} max_abs_error={error:.9g}")
