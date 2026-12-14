"""Recompute exact graph minima on Pell families and check the signed cubic."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def minimum_up_to(a, b, c, cap):
    """Enumerate outer products first. Return the least eligible sum <= cap."""
    target = (b + 1) * a + c
    first = isqrt(4 * a * (b * a + c)) + 1
    last = min(cap, target - 1)
    best = None
    A = a
    while first <= last and 2 * A < target:
        product_cap = (last * last - 1) // 4
        if A * (target - A) > product_cap:
            break
        for B in range(target - A, product_cap // A + 1):
            product = A * B
            for s in range(max(first, isqrt(4 * product) + 1), last + 1):
                square = s * s - 4 * product
                diff = isqrt(square)
                if diff * diff == square and (s - diff) % 2 == 0 and (s - diff) // 2 >= a:
                    assert diff > 0 and a <= A < B and s < target <= A + B
                    best, last = s, s - 1
                    break
        A += 1
    return best


def multiply(left, right, b):
    x, s = left
    u, v = right
    return x * u + b * s * v, x * v + u * s


def shift(seed, step, n, b):
    if n < 0:
        step = (step[0], -step[1])
    x = seed
    for _ in range(abs(n)):
        x = multiply(x, step, b)
    return x


@lru_cache(maxsize=None)
def fibonacci_lucas(n):
    f, following = 0, 1
    for _ in range(n):
        f, following = following, f + following
    return f, 2 * following - f


def verify_reference():
    cases = 0
    for b, c in ((2, 0), (2, 3), (3, 0), (5, 30), (8, 7)):
        for a in range(1, 111):
            expected = first_crossing(a, b, c)
            s = expected[0] if expected else None
            target = (b + 1) * a + c
            assert minimum_up_to(a, b, c, target) == s
            if s:
                assert minimum_up_to(a, b, c, s - 1) is None
            cases += 1
    print(f"independent minimum comparisons={cases}")


def cubic_tests():
    counts = Counter()
    for b, c in ((2, 0), (2, 3), (3, 0), (5, 30), (8, 7)):
        for a in range(1, 401):
            x = 2 * b * a + c
            for d in range(1, 21):
                square = 4 * a * (b * a + c) + d * d
                s = isqrt(square)
                if s * s != square:
                    continue
                N = c * c - b * d * d
                assert x * x - b * s * s == N != 0
                counts["central"] += 1
                for i in range(-4, 5):
                    for j in range(-7, 8):
                        m, e = b * i + j, c + j - b * i
                        for ell in range(-7, 8):
                            T = m * m - b * ell * ell
                            K = e * e - N - T
                            gap2 = (s + ell) ** 2 - 4 * (a + i) * (b * a + c + j)
                            X, V = b * gap2, m * s - ell * x
                            assert X == K - 2 * (m * x - b * ell * s)
                            assert (X - K) ** 2 - 4 * b * V * V == 4 * N * T
                            assert 2 * T * x == m * (K - X) + 2 * b * ell * V
                            assert K * K - 4 * N * T == (N - T) ** 2 + e * e * (e * e - 2 * N - 2 * T)
                            counts["labels"] += 1
                            if gap2 <= 0 or isqrt(gap2) ** 2 != gap2:
                                continue
                            q = isqrt(gap2)
                            Y = 2 * b * q * V
                            assert Y * Y == X * ((X - K) ** 2 - 4 * N * T)
                            counts["square_labels"] += 1
                            if N < 0 and T < 0:
                                assert (K * K == 4 * N * T) == (e == 0 and N == T)
                            disc = 16 * N * T * (K * K - 4 * N * T) ** 2
                            u, v = 9 * X - 6 * K, 27 * Y
                            p = 81 * (K * K - 4 * N * T) - 108 * K * K
                            r = 54 * (-2 * K) ** 3 - 243 * (-2 * K) * (K * K - 4 * N * T)
                            assert v * v == u ** 3 + p * u + r
                            assert -4 * p ** 3 - 27 * r * r == 9 ** 6 * disc
                            counts["nonsingular"] += disc != 0
    print("cubic", " ".join(f"{key}={value}" for key, value in counts.items()))


def original_fibonacci():
    cases = []
    for n in range(8, 49):
        f, luc = fibonacci_lucas(2 * n)
        a, s = f - 3, 2 * luc
        assert s * s == 4 * a * (5 * a + 30) + 14 ** 2
        for k in (1, 2):
            r = 1 if n % 2 else 2
            while fibonacci_lucas(2 * r)[0] < k + 2:
                r += 2
            fr, lr = fibonacci_lucas(2 * r)
            i, ell = 3 + fr, 2 * lr
            A, B = a + i, 5 * (a + i)
            # For matching parity this difference is 4 times Lucas(n-r).
            diff = 4 * fibonacci_lucas(abs(n - r))[1]
            inner = ((s + ell - diff) // 2, (s + ell + diff) // 2)
            assert inner[0] * inner[1] == A * B and sum(inner) == s + ell
            assert a + k <= min(A, inner[0]) and s + ell < 6 * (a + k) + 30 <= A + B
            actual = minimum_up_to(a + k, 5, 30, s + ell)
            assert actual is not None and s < actual <= s + ell
            if actual < s + ell:
                # Identify an actual nonsingular label for the smaller observed minimum.
                nonsingular = False
                target = 6 * (a + k) + 30
                cap = (actual * actual - 1) // 4
                A = a + k
                while 2 * A < target and A * (target - A) <= cap:
                    for B in range(target - A, cap // A + 1):
                        q2 = actual * actual - 4 * A * B
                        if isqrt(q2) ** 2 != q2 or (actual - isqrt(q2)) % 2:
                            continue
                        if (actual - isqrt(q2)) // 2 < a + k:
                            continue
                        i0, j0 = A - a, B - 5 * a - 30
                        m, e = 5 * i0 + j0, 30 + j0 - 5 * i0
                        T = m * m - 5 * (actual - s) ** 2
                        K = e * e + 80 - T
                        nonsingular |= T != 0 and K * K != -320 * T
                    A += 1
                assert nonsingular
            cases.append((n, k, a, s, ell, actual - s))
    for k in (1, 2):
        chosen = [row for row in cases if row[1] == k]
        exceptions = [row for row in chosen if row[-1] < row[-2]]
        digest = sha256("".join(" ".join(map(str, row)) + "\n" for row in chosen).encode("ascii"))
        print(f"d=14 k={k} n=8..48 minima={len(chosen)} finite_exceptions={len(exceptions)} "
              f"sha256={digest.hexdigest()}")
    assert minimum_up_to(19, 5, 30, 108) == 99
    row = next(row for row in cases if row[:2] == (28, 2))
    assert row[2] == 225851433714 and row[-2:] == (94, 89)
    print("finite exceptions n=4 k=1 observed=5 eventual=14, n=28 k=2 observed=89 eventual=94")


def moving_difference():
    count = 0
    digest = sha256()
    for b, c, step in ((2, 0, (3, 2)), (5, 30, (9, 4))):
        unit_square = multiply(step, step, b)
        for d in range(1, 65):
            N = c * c - b * d * d
            if N >= 0:
                continue
            for n in (11, 12, 31, 32):
                x, s = shift((c, d), step, n, b)
                a, rem = divmod(x - c, 2 * b)
                assert rem == 0 and s * s == 4 * a * (b * a + c) + d * d
                for k in (1, 3, 13):
                    m, ell = -x, s
                    h = 0
                    lowest_i = k + (c + b) // (b + 1)
                    while m + c < 2 * b * lowest_i:
                        m, ell = multiply((m, ell), unit_square, b)
                        h += 1
                    i, rem = divmod(m + c, 2 * b)
                    assert rem == 0 and m * m - b * ell * ell == N
                    midpoint = shift((x, s), step, -h, b)
                    diff = 2 * abs(midpoint[1])
                    inner = ((s + ell - diff) // 2, (s + ell + diff) // 2)
                    t = a + k
                    assert t <= inner[0] < inner[1] and t <= a + i
                    assert sum(inner) < (b + 1) * t + c <= (b + 1) * (a + i)
                    assert inner[0] * inner[1] == b * (a + i) ** 2
                    assert b * ell * ell >= b * d * d - c * c
                    digest.update(f"{b} {c} {d} {n} {k} {i} {ell} {diff}\n".encode("ascii"))
                    count += 1
    print(f"varying d exact companions={count} sha256={digest.hexdigest()}")


def positive_norm_ages():
    step = (9, 4)
    hits = []
    # The two central seeds exhaust the strip because x=30,40,50,60 are the only choices.
    central_seeds = [(x, s) for x in (30, 40, 50, 60) for s in range(-31, 32)
                     if x * x - 5 * s * s == 895]
    assert sorted(central_seeds) == [(30, -1), (30, 1)]
    for sign in (1, -1):
        for parity in (1, 0):
            n = 30 + parity
            x, s = shift((30, sign), step, n, 5)
            a = (x - 30) // 10
            options = []
            for seed_a in range(445):
                ell2 = 4 * seed_a * (5 * seed_a + 30) + 1
                ell = -isqrt(ell2)
                if ell * ell != ell2:
                    continue
                product = 5 * (a - seed_a) ** 2
                gap2 = (s + ell) ** 2 - 4 * product
                if gap2 <= 0 or isqrt(gap2) ** 2 != gap2:
                    continue
                q = isqrt(gap2)
                assert (s + ell - q) % 2 == 0
                J = seed_a + 5
                assert (s + ell - q) // 2 >= a - J
                assert s + ell < 6 * (a - J) + 30 == 6 * (a - seed_a)
                options.append(J)
            hits.append(min(options))
    assert hits == [27, 449, 31, 5]
    print("d=1 least backward lags from all balanced labels through 449:", *hits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer checks require assertions.")
    verify_reference()
    cubic_tests()
    original_fibonacci()
    moving_difference()
    positive_norm_ages()
