"""Rational enclosures for the two values of the periodic function in phase.tex."""

from fractions import Fraction as Q
from math import isqrt


SCALE = 1 << 96


def floor_scaled(value):
    return value.numerator * SCALE // value.denominator


def enclose_unit_log(value):
    """1 <= value <= 2, using positive terms in the atanh series."""
    assert 1 <= value <= 2
    t = (value - 1) / (value + 1)
    terms = 24
    partial = sum(2 * t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return partial, partial + tail


LOG_TWO = enclose_unit_log(Q(2))


def log_bounds(value):
    """Enclose natural log for a positive rational, including arguments below one."""
    assert value > 0
    if value < 1:
        lo, hi = log_bounds(1 / value)
        return -hi, -lo
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value < 2 ** exponent:
        exponent -= 1
    normalized = value / (1 << exponent)
    left = floor_scaled(normalized)
    right = -floor_scaled(-normalized)
    lo = enclose_unit_log(Q(left, SCALE))[0] + exponent * LOG_TWO[0]
    hi = enclose_unit_log(Q(right, SCALE))[1] + exponent * LOG_TWO[1]
    return Q(floor_scaled(lo), SCALE), Q(-floor_scaled(-hi), SCALE)


def inverse_step(bound, upper):
    """One outward-rounded inverse step in units of 2^(-96)."""
    radicand = bound * bound + 4 * bound * SCALE
    root = isqrt(radicand)
    if upper:
        return (bound + root + 2) // 2
    return (bound + root) // 2


def fatou_bounds(x):
    steps = 2048
    initial = Q(4, x - 2)
    assert initial >= 1
    lower, upper = floor_scaled(initial), -floor_scaled(-initial)
    for _ in range(steps):
        lower = inverse_step(lower, False)
        upper = inverse_step(upper, True)
    lo, hi = Q(lower, SCALE), Q(upper, SCALE)
    assert lo >= 2
    # Interval arithmetic, including the negative coefficient in the asymptotic series.
    left = lo + log_bounds(lo)[0] + 1 / (2 * hi) - 1 / (3 * lo**2) + Q(13, 36) / hi**3
    right = hi + log_bounds(hi)[1] + 1 / (2 * lo) - 1 / (3 * hi**2) + Q(13, 36) / lo**3
    error = 2 / lo**4
    return left - steps - error, right - steps + error


def escape_bounds(x):
    steps = 8
    w = Q(x)
    for _ in range(steps):
        w = 1 + w * w / 4
    lo, hi = log_bounds(w / 4)
    return lo / 2**steps, (hi + 4 / w**2) / 2**steps


def phase_bounds(x):
    g_low, g_high = escape_bounds(x)
    assert g_low > 0
    logs = log_bounds(g_low)[0], log_bounds(g_high)[1]
    ratios = [p / q for p in logs for q in LOG_TWO]
    left, right = fatou_bounds(x)
    return left + min(ratios), right + max(ratios)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to check the rational interval endpoints.")
    # On a = 2^(2^k), the target escape rate is log(2).
    left = Q(6712473427049, 10**12)
    right = Q(6712473427050, 10**12)
    assert escape_bounds(1 + left)[1] < LOG_TWO[0]
    assert escape_bounds(1 + right)[0] > LOG_TWO[1]
    print("6.712473427049 < inverse_G(log 2) - 1 < 6.712473427050")
    intervals = {}
    for x, left, right in [(4, 23584887100, 23584887101), (6, 23584874683, 23584874684)]:
        lo, hi = phase_bounds(x)
        assert Q(left, 10**11) < lo <= hi < Q(right, 10**11)
        intervals[x] = lo, hi
        print(f"x={x}: 0.{left} < Pi(log2 G(x)) < 0.{right}")
    difference = intervals[4][0] - intervals[6][1]
    assert difference > Q(124, 10**9)
    print("Strict separation > 124/10^9. All calculations used integer or rational bounds.")


if __name__ == "__main__":
    main()
