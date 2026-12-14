"""Compare all bounded-window graph witnesses with rational-slope progressions."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt


def ceil_div(x, y):
    return -(-x // y)


def sum_limit(a, b, c, width):
    """Exact floor of 2 sqrt(a(ba+c)) + width."""
    v = width.denominator
    return (isqrt(4 * a * (b * a + c) * v * v) + width.numerator) // v


def by_graph(X, Y, b, c, width):
    events = set()
    for a in range(X, Y):
        target = (b + 1) * a + c
        first = isqrt(4 * a * (b * a + c)) + 1
        last = min(target - 1, sum_limit(a, b, c, width))
        if last < first:
            continue
        cap = (last * last - 1) // 4
        u = a
        # When 2u >= target and v > u, the product exceeds last^2/4.
        while 2 * u < target and u * (target - u) <= cap:
            for v in range(target - u, cap // u + 1):
                product = u * v
                for s in range(max(first, isqrt(4 * product) + 1), last + 1):
                    square = s * s - 4 * product
                    d = isqrt(square)
                    if d * d == square and (s - d) % 2 == 0 and (s - d) // 2 >= a:
                        assert d > 0 and a <= u < v and s < target <= u + v
                        events.add((a, s, product, u - a, v - b * a))
            u += 1
    return events


def by_slopes(X, Y, b, c, width):
    events = set()
    W = ceil_div(width.numerator, width.denominator)
    # The slack identity gives h <= 2 sqrt(b+c/X) W + W^2/(2X).
    root_bound = isqrt(b + ceil_div(c, X)) + 1
    max_height = 2 * root_bound * W + ceil_div(W * W, 2 * X)
    max_sum = sum_limit(Y - 1, b, c, width)
    max_difference = isqrt(2 * max_sum * W)
    for height in range(max_height + 1):
        for r in range(height // (b - 1) + 1):
            k = c + height - b * r
            shift = k - b * r
            # For nonzero shift at least one reduced denominator is <= sqrt(a+r).
            # For zero shift the upper slope has pq/gcd(q,b) dividing a+r.
            factor = b if shift == 0 else 1
            largest_p = isqrt(factor * (Y - 1 + r))
            for p in range(1, largest_p + 1):
                middle = isqrt(b * p * p)
                radius = ceil_div(p * (max_difference + abs(shift)), X + r) + 1
                for q in range(max(1, middle - radius), middle + radius + 1):
                    g = gcd(q, b)
                    if gcd(p, q) != 1 or shift % g or (shift == 0 and q * q <= b * p * p):
                        continue
                    modulus = q // g
                    residue = -(shift // g) * pow((b // g) * p, -1, modulus) % modulus
                    start = p * residue - r
                    step = p * modulus
                    for a in range(start + ceil_div(X - start, step) * step, Y, step):
                        u, v = a + r, b * a + k
                        if u >= v or v <= 0:
                            continue
                        x, y = q * (u // p), p * (v // q)
                        s = x + y
                        if x == y or min(x, y) < a or s >= (b + 1) * a + c:
                            continue
                        if s <= sum_limit(a, b, c, width):
                            assert u % p == 0 and v % q == 0 and x * y == u * v
                            events.add((a, s, u * v, r, k))
    return events


def verify():
    cases = ((2, 0, Fraction(2)), (2, 1, Fraction(9, 4)),
             (3, 2, Fraction(7, 2)), (5, 30, Fraction(3, 4)),
             (5, 30, Fraction(11, 4)), (8, 1, Fraction(5, 2)),
             (12, 6, Fraction(7, 4)))
    totals = Counter()
    example = None
    for b, c, w in cases:
        for X in (1024, 8192):
            graph = by_graph(X, 2 * X, b, c, w)
            slopes = by_slopes(X, 2 * X, b, c, w)
            assert graph == slopes, (b, c, X, w, sorted(graph ^ slopes)[:3])
            canonical = {event[:3] for event in graph}
            per_parameter = Counter(a for a, s, product in canonical)
            totals.update(instances=X, raw=len(graph), canonical=len(canonical),
                          hits=len(per_parameter))
            for a, s, product, r, k in sorted(graph):
                if b == 2 and c == 0 and (r, k) == (0, 2):
                    assert (a, s, product, 1, 0) in graph
                    if example is None:
                        example = (a, s, product)
            digest = sha256()
            for event in sorted(canonical):
                digest.update((" ".join(map(str, event)) + "\n").encode("ascii"))
            print(f"b={b} c={c} X={X} W={w} raw={len(graph)} "
                  f"canonical={len(canonical)} hits={len(per_parameter)} "
                  f"sha256={digest.hexdigest()}")
    assert example and totals["raw"] > totals["canonical"] > totals["hits"]
    print("total", " ".join(f"{k}={n}" for k, n in totals.items()))
    print(f"reflected outer factors (a,2a+2) and (a+1,2a): (a,s,P)={example}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer assertions must be enabled.")
    verify()
