"""Compare signed singular labels, the two grids, and actual graph minima."""
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "pell-neighbours"))
from check_orbits import fibonacci_lucas, first_crossing, multiply


def log_row(digest, *values):
    digest.update((" ".join(map(str, values)) + "\n").encode("ascii"))


def square_part(value, support):
    """Only primes dividing support can have odd valuation in the input."""
    kernel = 1
    for prime in range(2, support + 1):
        if support % prime:
            continue
        while support % prime == 0:
            support //= prime
        odd = False
        while value % prime == 0:
            value //= prime
            odd = not odd
        if odd:
            kernel *= prime
        if support == 1:
            break
    assert isqrt(value) ** 2 == value
    return kernel


def range_of_centres(b, c, d, unit, stop):
    x, s = c, d
    for n in range(1, stop + 1):
        x, s = multiply((x, s), unit, b)
        a, remainder = divmod(x - c, 2 * b)
        if not remainder and a >= 250:
            yield n, a, s


def graph_labels(a, s, b, c, N, K):
    """All graph witnesses of strictly smaller sum at lag K, product first."""
    t = a - K
    target = (b + 1) * t + c
    assert s < target
    cap = ((s - 1) ** 2 - 1) // 4
    outside = t
    labels = {}
    exact = [0] * (K + 1)
    witnesses = [None] * (K + 1)
    while 2 * outside < target and outside * (target - outside) <= cap:
        for other in range(target - outside, cap // outside + 1):
            product = outside * other
            for total in range(isqrt(4 * product) + 1, s):
                q2 = total * total - 4 * product
                q = isqrt(q2)
                if q * q != q2 or (total - q) % 2:
                    continue
                inside, partner = (total - q) // 2, (total + q) // 2
                assert t <= outside < inside < partner < other
                i, j, drop = outside - a, other - b * a - c, s - total
                start = max(0, -i, -((i + j) // (b + 1)))
                assert start <= K
                if drop > exact[start]:
                    exact[start] = drop
                    witnesses[start] = (inside, partner, outside, other)
                m, e = b * i + j, c + j - b * i
                norm = m * m - b * drop * drop
                if m < 0 and norm > 0 and (e * e - N - norm) ** 2 == 4 * N * norm:
                    labels[(c - 2 * b * i, -c - 2 * j, drop)] = start
        outside += 1
    for k in range(1, K + 1):
        if exact[k - 1] > exact[k]:
            exact[k] = exact[k - 1]
            witnesses[k] = witnesses[k - 1]
    return labels, exact, witnesses


def square_labels(a, s, b, c, w, K):
    x = 2 * b * a + c
    D = square_part(x - w, 2 * b * w)
    E = square_part(x + w, 2 * b * w)
    U, V = isqrt((x - w) // D), isqrt((x + w) // E)
    scale = Fraction(s, U * V)
    assert scale * scale * b == D * E
    assert (2 * w) % gcd(U, V) ** 2 == 0
    result = {}
    # Both square terms are bounded by this common sum bound.
    cap = 2 * b * (b + 1) * K + 2 * b * (c + w) + w
    for u in range(1, isqrt(cap // D) + 1):
        for v in range(1, isqrt(cap // E) + 1):
            drop = scale * u * v
            if drop.denominator != 1:
                continue
            first, second = w + D * u * u, -w + E * v * v
            for p1, p2 in ((first, second), (second, first)):
                i, rem_i = divmod(c - p1, 2 * b)
                j, rem_j = divmod(-c - p2, 2)
                if rem_i or rem_j:
                    continue
                start = max(0, -i, -((i + j) // (b + 1)))
                if start > K:
                    continue
                q = scale * abs(U * v - V * u)
                assert q.denominator == 1 and q > 0
                total = s - drop.numerator
                outside, other = a + i, b * a + c + j
                assert total ** 2 - 4 * outside * other == q * q
                assert (total - q.numerator) % 2 == 0
                assert a - start <= outside < (total - q.numerator) // 2
                assert total < (b + 1) * (a - K) + c
                result[(p1, p2, drop.numerator)] = start
    return result, (D, E, scale.denominator)


def nonsquare_labels(a, s, b, c, N, K):
    x = 2 * b * a + c
    result = {}
    for p in range(-c // (2 * b) - 1, K + 1):
        u = 2 * b * p + c
        if u <= 0 or u * u <= N:
            continue
        h2, remainder = divmod(u * u - N, b)
        h = isqrt(h2)
        if remainder or h * h != h2:
            continue
        test = 2 * N * (x * u + b * s * h + N)
        first = p + (c + b) // (b + 1)
        if isqrt(test) ** 2 == test and first <= K:
            result[(u, u, h)] = max(0, first)
    return result


def scan():
    # The composite slopes include rational scales with denominators 2 and 3.
    cases = [
        (5, 30, 10, (9, 4), 21), (2, 3, 2, (3, 2), 14),
        (3, 2, 1, (2, 1), 20), (8, 3, 1, (3, 1), 18),
        (12, 4, 1, (7, 2), 12), (18, 19, 2, (17, 4), 10),
        (5, 30, 1, (9, 4), 14), (2, 5, 1, (3, 2), 14),
    ]
    digest = sha256()
    centres = labels_count = comparisons = exceptions = oracle_checks = 0
    types = set()
    for b, c, d, step, stop in cases:
        N, K = c * c - b * d * d, 14
        w = isqrt(N)
        for n, a, s in range_of_centres(b, c, d, step, stop):
            assert s * s == 4 * a * (b * a + c) + d * d
            actual_labels, exact, witnesses = graph_labels(a, s, b, c, N, K)
            if w * w == N:
                predicted, squares = square_labels(a, s, b, c, w, K)
                types.add((b, *squares))
            else:
                predicted = nonsquare_labels(a, s, b, c, N, K)
            assert actual_labels == predicted
            centres += 1
            labels_count += len(predicted)
            for k, value in enumerate(exact):
                predicted_drop = max((label[2] for label, first in predicted.items()
                                      if first <= k), default=0)
                assert predicted_drop <= value
                if value:
                    p, q, U, V = witnesses[k]
                    assert a-k <= U < p < q < V and p*q == U*V
                    assert p+q == s-value < (b+1)*(a-k)+c <= U+V
                if k in (0, 3, 9, K):
                    assert first_crossing(a-k, b, c)[0] == s-value
                    oracle_checks += 1
                comparisons += 1
                exceptions += value != predicted_drop
                log_row(digest, b, c, d, n, a, k, value, predicted_drop)
    assert any(item[-1] > 1 for item in types)
    print(f"central solutions={centres} exact signed singular labels={labels_count} "
          f"graph minima={comparisons} sum-first comparisons={oracle_checks}")
    print(f"finite discrepancies from eventual profiles={exceptions} sha256={digest.hexdigest()}")
    print("squarefree types (b,D,E,denominator)", sorted(types))


def lucas_graph():
    from check_lucas_records import half_drop
    digest = sha256()
    mismatches = exact_sites = 0
    example = None
    for n in range(6, 71):
        f, luc = fibonacci_lucas(2 * n)
        a, s = luc - 3, 10 * f
        K = 24 if n in (12, 23, 57) else 10
        labels, exact, witnesses = graph_labels(a, s, 5, 30, 400, K)
        for k, value in enumerate(exact):
            prediction = 2 * half_drop(k, (-1) ** n)
            assert prediction == max((q[2] for q, lag in labels.items() if lag <= k), default=0)
            assert value >= prediction
            if value != prediction:
                mismatches += 1
                if example is None:
                    example = (n, a, k, value, prediction, witnesses[k])
            log_row(digest, n, k, value, prediction)
            exact_sites += 1
    print(f"Lucas n=6..70 exact graph minima={exact_sites} "
          f"finite exceptions={mismatches} sha256={digest.hexdigest()}")
    assert example == (6, 319, 1, 2, 0, (696, 742, 318, 1624))
    assert first_crossing(318, 5, 30)[0] == 1438
    print("first finite exception (n,a,k,actual drop,grid drop,inner and outer factors)", example)


def below_scaled_excess(k, drop, numerator, denominator):
    """Decide 2*sqrt(5)*k-drop <= (numerator/denominator)*sqrt(2*k)."""
    q, p = denominator, numerator
    assert 20*k*k >= drop*drop and p >= 0 and q > 0
    left = 20*q*q*k*k-q*q*drop*drop-2*p*p*k
    return left <= 0 or left*left <= 8*drop*drop*q*q*p*p*k


def torus_sample():
    from check_lucas_records import half_drop
    # The two observations are separated by floor((1/2)*sqrt(2*k/5)).
    # The count is for the exact grid. The graph agrees in the proven window.
    lower, upper = 4096, 254096
    for sign in (-1, 1):
        single_quarter = single_half = joint_quarter = 0
        digest = sha256()
        for k in range(lower, upper):
            score = 2*half_drop(k, sign)
            at_quarter = below_scaled_excess(k, score, 1, 4)
            at_half = below_scaled_excess(k, score, 1, 2)
            assert not at_quarter or at_half
            single_quarter += at_quarter
            single_half += at_half
            late = k + isqrt(k // 10)
            late_low = below_scaled_excess(late, 2*half_drop(late, sign), 1, 4)
            joint_quarter += at_quarter and late_low
            digest.update(bytes([at_quarter, at_half, late_low]))
        print(f"Lucas grid z={sign:+d} k=[{lower},{upper}) one-point y=1/4:{single_quarter} "
              f"y=1/2:{single_half} joint y=1/4:{joint_quarter} sha256={digest.hexdigest()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    scan()
    lucas_graph()
    torus_sample()
