"""Exact gcd and physical endpoint certificates for the cubic-width example."""

from collections import Counter
from math import gcd, lcm, prod


def polynomial_product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i + j] += x * y
    return result


def determinant(matrix):
    """Integer fraction-free elimination with row pivoting."""
    size = len(matrix)
    sign = previous = 1
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if matrix[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            matrix[pivot_row], matrix[k] = matrix[k], matrix[pivot_row]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                entry = matrix[i][j] * pivot - matrix[i][k] * matrix[k][j]
                value, remainder = divmod(entry, previous)
                assert remainder == 0
                matrix[i][j] = value
        previous = pivot
    return sign * matrix[-1][-1]


def sylvester_resultant(first, second):
    m, n = len(first) - 1, len(second) - 1
    rows = [[0] * i + first[::-1] + [0] * (n - 1 - i) for i in range(n)]
    rows.extend([0] * j + second[::-1] + [0] * (m - 1 - j) for j in range(m))
    return determinant(rows)


def prime_factors(number):
    factors = Counter()
    prime = 2
    while prime * prime <= number:
        while number % prime == 0:
            number //= prime
            factors[prime] += 1
        prime = 3 if prime == 2 else prime + 2
    if number > 1:
        factors[number] += 1
    return factors


def check_resultants():
    cases = (
        ([0, 5, 0, 4], [-1, 0, 4], ([0], [0, 2], [1, 2])),
        ([-5, -22, 2, 8], [-2, 2, 8], ([0], [-1, -4], [-3, -4])),
    )
    resultants = []
    for partner, a, shifts in cases:
        for shift in shifts:
            norm = polynomial_product([-1, 0, 1], polynomial_product(a, a))
            for i, coefficient in enumerate(polynomial_product(shift, shift)):
                norm[i] -= 2 * coefficient
            resultants.append(sylvester_resultant(partner, norm))
    assert tuple(x % 7 for x in resultants) == (5, 6, 6, 1, 3, 2)
    primes = sorted({p for value in resultants for p in prime_factors(abs(value))})
    orders = []
    for modulus in primes:
        r, t = 1, 0
        for exponent in range(1, 2 * modulus + 3):
            r, t = (3 * r + 4 * t) % modulus, (2 * r + 3 * t) % modulus
            if (r, t) == (1, 0):
                orders.append(exponent)
                break
        else:
            raise AssertionError(f"order not found modulo {modulus}")
    period = lcm(*orders)
    assert period == 42840
    print("Resultants:", *resultants)
    print("Exceptional primes:", *primes)
    print("Orders of the Pell unit:", *orders, "common period:", period)


def all_divisors(factors):
    divisors = [1]
    for prime, exponent in sorted(factors.items()):
        powers = [prime**j for j in range(exponent + 1)]
        divisors = [d * power for d in divisors for power in powers]
    return sorted(divisors)


def check_physical_example(index):
    r, t = 1, 0
    for _ in range(index):
        r, t = 3 * r + 4 * t, 2 * r + 3 * t
    h = 2 * r
    p, q = t * (h*h - 1), r * (h*h - 3)
    M, Q, N = 2*p + h*t, q + 4*h, 2*(q - 4*h) + 2*r*r - 5
    points = ((p, M), (p + h, M - 2*h - 1), (p + h + 1, M - 2*h - 3))
    outside = [first * second for first, second in points]
    V = Q * N
    endpoints = [(U + V) // 3 for U in outside]
    X, W = min(endpoints), 100 * h*h
    assert r*r - 2*t*t == q*q - 2*p*p == 1
    assert outside[1] - outside[0] == t - 2*h*h - h
    assert outside[2] - outside[0] == (h + 1) * (t - 2*h - 3)
    assert 2*(V - 2*outside[0]) == -64*h*h - 27*h + 4
    assert len(set(endpoints)) == 3
    divisor_counts = []
    for (first, second), U, D in zip(points, outside, endpoints):
        x, y = sorted((Q * second, first * N))
        total = x + y
        assert X <= D < 2*X and D <= x < y and D <= U < V
        assert x*y == U*V and total < 3*D <= U + V < 3*(D + 1)
        assert max(0, total - W)**2 <= 8*D*D < total*total
        assert gcd(first, Q) == gcd(second, N) == 1
        assert first == min(U // gcd(U, f) for f in (x, y))
        assert first*first <= X <= 4*first*first
        factors = Counter()
        for number in (first, second, Q, N):
            factors.update(prime_factors(number))
        assert prod(prime**exp for prime, exp in factors.items()) == U*V
        divisors = all_divisors(factors)
        divisor_counts.append(len(divisors))
        for site, expected in ((D, [U]), (D + 1, [])):
            eligible = [d for d in divisors if site <= d and d*d < U*V
                        and d + U*V // d >= 3*site]
            assert eligible == expected
        if first != p:
            assert 0 < abs(D - endpoints[0]) <= W
            assert 0 < (first - p)**2 * X <= min(first, p)**2 * W
    (p0, m0), (p1, m1), (p2, m2) = points
    det = (p1 - p0)*(m2 - m0) - (m1 - m0)*(p2 - p0)
    assert det == 1
    print(f"j={index} h={h} X={X} W={W} endpoints={endpoints} "
          f"divisors={divisor_counts} determinant={det}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_resultants()
    for index in (1, 5):
        check_physical_example(index)
