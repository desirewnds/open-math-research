"""Exact checks for layer coefficients and duplicate short orientations."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt, log


@cache
def residue_ratio(b, residue):
    """Return kappa(residue) / zeta(2)^(-1) from primitive classes mod b."""
    total = weighted = 0
    for u in range(b):
        for v in range(b):
            if gcd(u, v, b) == 1:
                total += 1
                g = gcd(v, b)
                if residue % g == 0:
                    weighted += g
    return Fraction(weighted, total)


def euler_ratio(b, residue):
    ratio = Fraction(1)
    m = b
    for prime in range(2, b + 1):
        if m % prime:
            continue
        e = 0
        while m % prime == 0:
            e += 1
            m //= prime
        h = sum(residue % (prime**i) == 0 for i in range(1, e + 1))
        s = Fraction(prime - 1, prime)
        local = s * (1 + s * min(h, e - 1) + int(h == e))
        ratio *= local / (1 - Fraction(1, prime**2))
    return ratio


def polynomial_weight(b, c, layer):
    """Group quadratics by their exact values at three arguments."""
    weights = {}
    for r in range(layer // (b - 1) + 1):
        k = c + layer - b * r
        values = tuple((a + r) * (b * a + k) for a in (0, 1, 2))
        weight = (1 if k == b * r else 2) * residue_ratio(b, k % b)
        assert weights.setdefault(values, weight) == weight
    return sum(weights.values())


def interval_weight(b, c, layer):
    last = layer // (b - 1)
    multiplicity = 2 * (last + 1)
    if (c + layer) % b == 0:
        t = (c + layer) // b
        overlap = max(0, min(last, t) - max(0, t - last) + 1)
        multiplicity -= overlap
    return multiplicity * euler_ratio(b, (c + layer) % b)


def check_weights():
    residues = layers = averages = 0
    for b in (2, 3, 5, 6, 7, 8, 10, 12, 15, 18, 20, 24):
        period = b * (b - 1)
        for residue in range(b):
            assert residue_ratio(b, residue) == euler_ratio(b, residue)
            residues += 1
        assert sum(residue_ratio(b, i) for i in range(b)) == b
        for c in (0, 1, b, b + 1, 6 * b):
            for layer in range(151):
                assert polynomial_weight(b, c, layer) == interval_weight(b, c, layer)
                layers += 1
            # In this full period (c+L)/b <= floor(L/(b-1)) whenever integral.
            first = (b - 1) * (c + b)
            difference = sum(
                polynomial_weight(b, c, layer + period) - polynomial_weight(b, c, layer)
                for layer in range(first, first + period)
            )
            mean = Fraction(2, b - 1) - residue_ratio(b, 0) / b**2
            assert difference / period**2 == mean
            averages += 1
    b = 5
    mean = Fraction(2, b - 1) - residue_ratio(b, 0) / b**2
    coefficient = Fraction(12 * b, 15) * mean
    assert (residue_ratio(b, 0), residue_ratio(b, 1), mean, coefficient) == (
        Fraction(5, 3), Fraction(5, 6), Fraction(13, 30), Fraction(26, 15)
    )
    print(f"{residues} local residue classes, {layers} layer weights, {averages} full-period means")
    print(f"b=5: mean layer slope in units 1/zeta(2) = {mean}; C*pi^2*5^(1/4) = {coefficient}")


def graph_witnesses(a, b, c, width):
    """Start at inner sums and differences, then try every possible outer divisor."""
    target = (b + 1) * a + c
    base = 4 * a * (b * a + c)
    largest = min(target - 1, isqrt(base) + width)
    witnesses = {}
    for s in range(isqrt(base) + 1, largest + 1):
        for d in range(2 - s % 2, min(isqrt(s * s - base), s - 2 * a) + 1, 2):
            x = (s - d) // 2
            product = x * (s - x)
            u = a
            while u < x and u * (target - u) <= product:
                if product % u == 0:
                    witnesses.setdefault((s, product), []).append((u, product // u))
                u += 1
    return witnesses


def slope_witnesses(a, b, c, width):
    """Start at outer products, then enumerate primitive slopes with p^2 <= b*u."""
    target = (b + 1) * a + c
    base = 4 * a * (b * a + c)
    largest = min(target - 1, isqrt(base) + width)
    max_product = largest**2 // 4
    products = {}
    for u in range(a, (largest - 1) // 2 + 1):
        if u * (target - u) > max_product:
            break
        for v in range(target - u, max_product // u + 1):
            products.setdefault(u * v, (u, v))
    shows = {}
    for product, (u, v) in products.items():
        span = isqrt(largest**2 - 4 * product)
        lo, hi = (largest - span + 1) // 2, (largest + span) // 2
        for p in range(1, isqrt(b * u) + 1):
            if u % p:
                continue
            for q in range((lo * p + u - 1) // u, hi * p // u + 1):
                if gcd(p, q) != 1 or v % q or (v == b * u and q * q <= b * p * p):
                    continue
                x, y = u // p * q, v // q * p
                if min(x, y) >= a and x != y and base < (x + y)**2 and x + y <= largest:
                    shows.setdefault((x + y, product), set()).add((p, q))
    return shows


def check_orientations(b, c, first, stop, width):
    distinct = raw = witnesses = oriented = small_g = large_g = 0
    cutoff = 4
    for a in range(first, stop):
        hits = graph_witnesses(a, b, c, width)
        slopes = slope_witnesses(a, b, c, width)
        assert hits.keys() == slopes.keys()
        distinct += bool(hits)
        for (s, product), outers in hits.items():
            raw += len(outers)
            witnesses += 1
            u, v = min(outers)
            d = isqrt(s * s - 4 * product)
            direct = set()
            for inner in ((s - d) // 2, (s + d) // 2):
                common = gcd(inner, u)
                p, q = u // common, inner // common
                if p * p <= b * u and (v != b * u or q * q > b * p * p):
                    direct.add((p, q))
            assert direct == slopes[s, product] and 1 <= len(direct) <= 2
            oriented += len(direct)
            if len(direct) == 2:
                (p, q), (other, _) = sorted(direct)
                g = gcd(u // p, v // q)
                assert v != b * u and u == g * p * other and (v - b * u) % g == 0
                if g <= cutoff:
                    assert b * cutoff**2 * p**2 >= u
                    small_g += 1
                else:
                    assert g * p**2 <= u
                    large_g += 1
    assert oriented - witnesses == small_g + large_g
    typical = first**0.2 / log(first)**0.4
    print(f"b={b} c={c} [{first},{stop}) W={width} W/h(X)={width / typical:.2f} "
          f"a={distinct} raw={raw} canonical={witnesses} oriented={oriented} "
          f"surplus={small_g}+{large_g} (g<=4, g>4)")
    return raw - witnesses, small_g, large_g


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer assertions must be enabled.")
    check_weights()
    samples = (
        (2, 0, 1024, 1280, 2), (5, 0, 4096, 4352, 3),
        (5, 30, 4096, 4352, 3), (6, 7, 2048, 2304, 3),
        (5, 30, 1024, 1280, 12),
    )
    outcomes = [check_orientations(*sample) for sample in samples]
    assert all(sum(column) > 0 for column in zip(*outcomes))
