"""Exact checks of the common-class calculation and the reciprocal exception."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm


def frozen_labels(b, c, xi, width, p, q):
    """All integer points of the *real* frozen triangle satisfying both conventions."""
    assert q > p and gcd(p, q) == 1
    # The proposed sum at xi need not be integral when a residue is sampled.
    d = width.denominator
    root = isqrt(4 * xi * (b * xi + c) * (d * p * q) ** 2)
    top = (root + p * q * width.numerator) // d - (q * q + b * p * p) * xi - c * p * p
    labels = []
    for r in range(top // (q * q - p * p) + 1):
        for j in range((top - (q * q - p * p) * r) // (p * p) + 1):
            k = c + j - r
            if k % b == 0 and 0 <= k < b * r:
                continue
            if k == b * r and p >= q // gcd(q, b):
                continue
            labels.append((r, k))
    return labels


def occurs(b, p, q, a, r, k):
    return (a + r) % p == 0 and (b * a + k) % q == 0


def table(b, c, xi, width, p, q):
    labels = frozen_labels(b, c, xi, width, p, q)
    m = p * (q // gcd(b, q))
    values = [sum(occurs(b, p, q, a, r, k) for r, k in labels) for a in range(m)]
    assert max(values, default=0) <= 1
    return m, labels, values


def class_counts(b, slope, labels, values, g):
    p, q = slope
    d = gcd(b, q)
    gp, gn = gcd(g, p), gcd(g, q // d)
    assert gp * gn == g and gcd(gn, b // d) == 1
    counts = []
    for h in range(g):
        value = sum((r + h) % gp == 0 and k % d == 0
                    and (k // d + (b // d) * h) % gn == 0 for r, k in labels)
        assert value == sum(values[h::g])
        counts.append(value)
    return counts


def check_joint_periods():
    cases = (
        (2, 0, 768, Fraction(2), [(5, 7), (7, 10), (12, 17), (17, 24), (7, 9)]),
        (5, 4, 512, Fraction(3), [(4, 9), (9, 20), (5, 11), (11, 25), (13, 29)]),
        (8, 1, 960, Fraction(3), [(6, 17), (17, 48), (5, 14), (7, 20), (11, 31)]),
        (12, 6, 896, Fraction(3), [(9, 31), (31, 108), (9, 32), (8, 27),
                                    (13, 45), (15, 52), (11, 38), (19, 66)]),
        (18, 0, 1500, Fraction(4), [(4, 17), (17, 72), (5, 21), (7, 30),
                                    (9, 38), (19, 81)]),
    )
    totals = Counter()
    for b, c, xi, width, slopes in cases:
        events = {z: table(b, c, xi, width, *z) for z in slopes}
        for left, right in combinations(slopes, 2):
            p, q = left
            P, Q = right
            m, labels, values = events[left]
            M, other_labels, other_values = events[right]
            g, period = gcd(m, M), lcm(m, M)
            first = class_counts(b, left, labels, values, g)
            second = class_counts(b, right, other_labels, other_values, g)
            predicted = sum(a * z for a, z in zip(first, second))
            observed = sum(values[a % m] * other_values[a % M] for a in range(period))
            assert predicted == observed
            determinant, reciprocal = q * P - p * Q, q * Q - b * p * P
            assert determinant * reciprocal == P * Q * (q * q + b * p * p) - p * q * (Q * Q + b * P * P)
            assert (determinant * reciprocal) % g == 0
            if reciprocal == 0:
                assert m == M
                # Uniqueness after canonicalization requires the two strict bounds.
                for r, k in labels:
                    for R, K in other_labels:
                        if abs(k - b * R) < q and abs(K - b * r) < Q:
                            assert (k - b * R) % q or (K - b * r) % Q
                totals["reciprocal_pairs"] += 1
            totals["slope_pairs"] += 1
            totals["joint_period_residues"] += period
            totals["occupied_joint_residues"] += observed
            totals["conditioned_classes"] += 2 * g
    print("frozen triangles", " ".join(f"{k}={v}" for k, v in sorted(totals.items())))


def check_reciprocals():
    totals = Counter()
    for b in range(2, 16):
        if isqrt(b) ** 2 == b:
            continue
        for p in range(2, 9):
            mid = isqrt(b * p * p)
            for q in range(max(p + 1, mid - 2), mid + 3):
                if gcd(p, q) != 1:
                    continue
                d = gcd(b, q)
                P, Q = q // d, b * p // d
                assert gcd(P, Q) == 1 and q * Q == b * p * P
                m = p * P
                assert P * (Q // gcd(Q, b)) == m
                labels = [(r, k) for r in range(-2, 3) for k in sorted({-b, -1, 0, 2, b})]
                totals["slopes"] += 1
                for r, k in labels:
                    for a in range(m):
                        if not occurs(b, p, q, a, r, k):
                            continue
                        for R, K in labels:
                            ok = occurs(b, P, Q, a, R, K)
                            residual = (k - b * R) % q == 0 and (K - b * r) % Q == 0
                            assert residual == ok
                            totals["offset_tests"] += 1
                            if ok and abs(k - b * R) < q and abs(K - b * r) < Q:
                                assert k == b * R and K == b * r
                                A, B = a + r, b * a + k
                                left_x, left_y = q * (A // p), p * (B // q)
                                assert (left_y, left_x) == (Q * ((a + R) // P), P * ((b * a + K) // Q))
                                totals["short_reflections"] += 1
    # At equality in a strict size test the offsets can escape reflection.
    for k, K in [(3, 0), (0, 4)]:
        assert occurs(2, 2, 3, 12, 0, k) and occurs(2, 3, 4, 12, 0, K)
        assert k or K
    # On a homogeneous layer the lower slope can carry the smaller denominator.
    A, B, x, y = 209, 2508, 722, 726
    assert A * B == x * y and B == 12 * A and A < x < y < B
    assert (Fraction(x, A), Fraction(y, A)) == (Fraction(38, 11), Fraction(66, 19))
    print("reciprocal tests", " ".join(f"{k}={v}" for k, v in sorted(totals.items())),
          "strict_endpoints=2 lower_slope_mark=11")


def prime_powers(b):
    divisor = 2
    while divisor * divisor <= b:
        power = 0
        while b % divisor == 0:
            power += 1
            b //= divisor
        if power:
            yield divisor, power
        divisor += 1
    if b > 1:
        yield b, 1


def check_constant():
    tested = 0
    for b in range(2, 65):
        if isqrt(b) ** 2 == b:
            continue
        weights = [gcd(j, b) for i in range(b) for j in range(b) if gcd(i, j, b) == 1]
        factor = Fraction(1)
        for prime, power in prime_powers(b):
            factor *= 1 + Fraction(power * (prime - 1), prime + 1)
        assert factor == Fraction(sum(weights), len(weights))
        tested += 1
    print(f"Euler factor agrees with all primitive residue pairs for {tested} nonsquare b up to 64")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer assertions must be enabled.")
    check_joint_periods()
    check_reciprocals()
    check_constant()
