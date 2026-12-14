"""Check both Lucas lattice maxima and the leading constant for their records.

Run with Python 3 and no dependencies, for example
    python check_lucas_records.py
    python check_lucas_records.py --layers 100000
The report distinguishes actual integer layer counts from the affine model.
"""

import argparse
from decimal import Decimal, ROUND_FLOOR, localcontext
from functools import cmp_to_key
from hashlib import sha256
from math import isqrt


def ceil_div(value, divisor):
    return -(-value // divisor)


def parameters(z):
    return 3 + 2 * z, 3 - 2 * z, -12 - 8 * z, -12 + 8 * z


def best_product(short_square_cap, sum_square_cap):
    """An empty feasible set has value zero. This includes small lags."""
    short_square_cap = min(short_square_cap, sum_square_cap // 2)
    if short_square_cap < 1:
        return 0
    short = isqrt(short_square_cap)
    return short * isqrt(sum_square_cap - short * short)


def half_drop(k, z):
    c, cp, d, dp = parameters(z)
    first = best_product(k + c, 6 * k + d)
    second = 5 * best_product((k + cp) // 5, (6 * k + dp) // 5)
    return max(first, second)


def all_pairs(limit, z):
    """Independently enumerate all admissible pairs at their first lag."""
    c, cp, d, dp = parameters(z)
    values = [0] * (limit + 1)
    for scale, offset, intercept in ((1, c, d), (5, cp, dp)):
        for v in range(1, isqrt((limit + offset) // scale) + 1):
            for u in range(1, isqrt((6 * limit + intercept) // scale - v * v) + 1):
                first = max(0, scale * v * v - offset,
                            ceil_div(scale * (u * u + v * v) - intercept, 6))
                values[first] = max(values[first], scale * u * v)
    for k in range(1, limit + 1):
        values[k] = max(values[k], values[k - 1])
    return values


def layer_events(m, z):
    """All possible increases, with the right layer boundary assigned to m."""
    c, cp, d, dp = parameters(z)
    left, right = m * m - c, (m + 1) ** 2 - c
    candidates = {right}

    u_start = isqrt(6 * left + d - m * m)
    u_end = isqrt(6 * (right - 1) + d - m * m)
    for u in range(u_start + 1, u_end + 1):
        candidates.add(ceil_div(u * u + m * m - d, 6))

    w_start = isqrt((left + cp) // 5)
    w_end = isqrt((right - 1 + cp) // 5)
    for w in range(w_start, w_end + 1):
        lo = max(left, 5 * w * w - cp)
        hi = min(right - 1, 5 * (w + 1) ** 2 - cp - 1)
        candidates.add(lo)
        v_start = isqrt((6 * lo + dp) // 5 - w * w)
        v_end = isqrt((6 * hi + dp) // 5 - w * w)
        for v in range(v_start + 1, v_end + 1):
            candidates.add(ceil_div(5 * (v * v + w * w) - dp, 6))

    return [(k, half_drop(k, z)) for k in sorted(candidates)
            if left < k <= right and half_drop(k, z) > half_drop(k - 1, z)]


def floor_surd(a, b, denominator=1):
    """The floor of (a + b sqrt(5)) / denominator by integer arithmetic."""
    radical = isqrt(5 * b * b)
    if b < 0:
        radical = -radical - 1
    return (a + radical) // denominator


def ideal_layer(m):
    """Evaluate the derived step function at {m/sqrt(5)} exactly."""
    q = isqrt(m * m // 5)
    start = floor_surd(-5 * q, m)
    end = floor_surd(-25 * q, 5 * m + 6, 5)
    count = 1 + end - start
    if floor_surd(15 + 20 * q, -(4 * m + 5)) >= 0:
        count += 1
    if floor_surd(-5 * (q + 1), m + 1) >= 0:
        last = end - 5
        first = floor_surd(-20 * (q + 1), 5 + 4 * m, 5)
        same_boundary = floor_surd(-5 * (q + 1), m + 1) == 0
        count += 1 - (last - first) - same_boundary
    return count


def integrate_step_function():
    """Exact layer integral. Cuts are (a + b sqrt(5))/100 with a,b integral."""
    def compare(left, right):
        if left == right:
            return 0
        return 1 if floor_surd(left[0] - right[0], left[1] - right[1]) >= 0 else -1

    cuts = {(0, 0), (100, 0), (75, -25), (100, -20), (120, -20)}
    for h in range(-8, 12):
        cuts.update(((20 * h, 0), (20 * h, -24), (100 + 20 * h, -24),
                     (100 + 25 * h, -25)))
    cuts = sorted((p for p in cuts
                   if compare(p, (0, 0)) >= 0 and compare(p, (100, 0)) <= 0),
                  key=cmp_to_key(compare))
    rational, radical = 0, 0
    for (a, b), (c, d) in zip(cuts, cuts[1:]):
        p, q = a + c, b + d  # The midpoint is (p + q sqrt(5))/200.
        count = 1 + floor_surd(5 * p, 5 * q + 240, 200) - floor_surd(5 * p, 5 * q, 200)
        count += floor_surd(p - 150, q + 50) < 0
        if floor_surd(200 - p, -q - 40) < 0:
            end = floor_surd(5 * p - 1000, 5 * q + 240, 200)
            start = floor_surd(4 * p - 800, 4 * q + 200, 200)
            same_boundary = floor_surd(5 * p - 1000, 5 * q + 200, 200) == 0
            count += 1 - (end - start) - same_boundary
        rational += (c - a) * count
        radical += (d - b) * count
    assert (rational, radical) == (140, 117)
    return rational, radical


def rounded_floor(value):
    return int(value.to_integral_value(rounding=ROUND_FLOOR))


def distinct(points):
    ordered = []
    for point in sorted(points):
        if not ordered or point - ordered[-1] > Decimal("1e-56"):
            ordered.append(point)
    return ordered


def integrate_record_cells():
    """Integrate by intersecting transition lines, independent of the floor sum."""
    with localcontext() as context:
        context.prec = 70
        zero, one, five = Decimal(0), Decimal(1), Decimal(5)
        alpha = five.sqrt()
        beta = 6 / alpha
        lines = [(zero, zero), (one, zero), (alpha, -alpha)]
        lines.extend((h / beta, -5 / beta) for h in range(-1, 11))
        for j in (0, 1):
            for h in range(-1, 4):
                lines.append((five * (h + j / alpha) / 6, -five / (6 * alpha)))
        cuts = [zero, one]
        for i, (a, b) in enumerate(lines):
            for c, d in lines[i + 1:]:
                if b == d:
                    continue
                t = (c - a) / (b - d)
                if zero < t < one and zero <= a + b * t <= one:
                    cuts.append(t)
        for h in range(0, 11):
            t = (h - alpha) / 5
            if zero < t < one:
                cuts.append(t)
        cuts = distinct(cuts)
        integral = zero
        for left, right in zip(cuts, cuts[1:]):
            t = (left + right) / 2
            switches = distinct([a + b * t for a, b in lines
                                 if zero <= a + b * t <= one])
            winners = []
            for lo, hi in zip(switches, switches[1:]):
                x = (lo + hi) / 2
                j = int(x > alpha * (1 - t))
                h = rounded_floor(6 * x / 5 + (t - j) / alpha)
                assert h in (0, 1)
                first = Decimal(rounded_floor(5 * t + beta * x))
                second = 5 * j + alpha * h
                winners.append(max(first, second))
            winners.append(rounded_floor(5 * t + alpha) + alpha)
            assert all(a <= b for a, b in zip(winners, winners[1:]))
            count = sum(a < b for a, b in zip(winners, winners[1:]))
            integral += (right - left) * count
        expected = Decimal(7) / 5 + Decimal(117) * alpha / 100
        assert abs(integral - expected) < Decimal("1e-54")
        return len(cuts) - 1, format(integral, ".18f")


def check(arguments):
    pair_limit, first_layer, dense_last = 800, 12, 120
    if arguments.layers < dense_last:
        raise ValueError(f"--layers must be at least {dense_last}")
    for m in (9, 161):
        q = isqrt(m * m // 5)
        assert m * m - 5 * q * q == 1
        k = m * m - 5  # At the opening lag with z=+1, w-q is -1.
        assert isqrt((k + 1) // 5) == q - 1
    rational, radical = integrate_step_function()
    cells, coefficient = integrate_record_cells()
    print(f"exact step integral: ({rational}+{radical}*sqrt(5))/100")
    print(f"affine integration: cells={cells}, coefficient={coefficient}")
    digest = sha256()
    for z in (1, -1):
        c, _, _, _ = parameters(z)
        pairs = all_pairs(pair_limit, z)
        assert pairs == [half_drop(k, z) for k in range(pair_limit + 1)]
        dense_start = first_layer ** 2 - c + 1
        dense_end = (dense_last + 1) ** 2 - c
        dense = [(k, half_drop(k, z)) for k in range(dense_start, dense_end + 1)
                 if half_drop(k, z) > half_drop(k - 1, z)]
        sparse = [event for m in range(first_layer, dense_last + 1)
                  for event in layer_events(m, z)]
        assert sparse == dense

        total = model = exceptional = 0
        for m in range(first_layer, arguments.layers + 1):
            events = layer_events(m, z)
            predicted = ideal_layer(m)
            total += len(events)
            model += predicted
            exceptional += len(events) != predicted
            for lag, value in events:
                digest.update(f"{z},{lag},{value}\n".encode("ascii"))
        print(f"z={z:+d} pair oracle k=0..{pair_limit}; "
              f"dense/sparse k={dense_start}..{dense_end}: {len(dense)} records")
        print(f"z={z:+d} layers={first_layer}..{arguments.layers}; "
              f"exact grid records={total}, affine={model}, differing layers={exceptional}")
    print(f"sha256 of ordered z,lag,half-drop rows: {digest.hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--layers", type=int, default=20000,
                        help="last complete layer, inclusive (default 20000)")
    check(parser.parse_args())
