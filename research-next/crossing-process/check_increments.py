"""Check the clipped increment identity on finite staircases and crossing graphs."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from itertools import accumulate, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def synthetic():
    """Use literal lattice points on monotone arrays, including negative coordinates."""
    digest = sha256()
    cases = points = 0
    for increments in product(range(3), repeat=6):
        values = list(accumulate(increments, initial=-3))
        def value(a):
            return values[a + 3]
        def inverse(s):
            return bisect_right(values, s) - 4
        for left, stop, bottom, top, n, k in (
            (-3, -1, -5, 5, 1, 0), (-3, 0, -4, 2, 3, 1),
            (-2, 1, -1, 6, 2, 2), (-2, 2, -4, -1, 1, 4),
            (-1, 0, -2, -2, 0, 3), (0, 0, -2, 5, 2, 2),
            (-3, 1, -5, 6, 0, 0), (-2, 0, -1, 5, 3, 0),
        ):
            cells = {(a, s) for a in range(left, stop) for s in range(bottom, top)
                     if value(a) <= s and s + k < value(a + n)}
            columns = {(a, s) for s in range(bottom, top) for a in range(left, stop)
                       if inverse(s+k) - n < a <= inverse(s)}
            horizontal = sum(max(0, min(top, value(a+n)-k) - max(bottom, value(a)))
                             for a in range(left, stop))
            vertical = sum(max(0, min(stop, inverse(s)+1) - max(left, inverse(s+k)-n+1))
                           for s in range(bottom, top))
            assert cells == columns and len(cells) == horizontal == vertical
            cases += 1
            points += len(cells)
            digest.update(f"{increments} {cases} {len(cells)}\n".encode("ascii"))
    print(f"synthetic arrays=729 clipped rectangles={cases} total cells={points} "
          f"sha256={digest.hexdigest()}")


def graph(b, c, X):
    first, last = X // 2, 3 * X
    values = [first_crossing(a, b, c)[0] for a in range(first, last + 1)]
    assert all(u <= v for u, v in zip(values, values[1:]))
    def value(a):
        return values[a-first]
    low, high = value(X), value(2*X)
    lags = (1, 2, 3, 6, 11, 22)
    cutoffs = (0, 1, 2, 3, 7, 14, 27, 46, 83)
    assert value(first) < low and value(last) > value(2*X+max(lags)) + max(cutoffs)
    level_origin = value(first)
    inverse_array = [bisect_right(values, s) + first - 1
                     for s in range(level_origin, value(last))]
    def inverse(s):
        return inverse_array[s-level_origin]
    digest = sha256()
    overflow = below = 0
    cases = 0
    for n in lags:
        rises = [value(a+n)-value(a) for a in range(X, 2*X)]
        multiplicities = Counter()
        for a in range(X, 2*X):
            for s in range(value(a), value(a+n)):
                assert X <= a < 2*X and a <= inverse(s) < a+n
                multiplicities[s] += 1
        assert max(multiplicities.values()) <= n
        upper_limit = value(2*X+n)
        boundary = n * (value(X+n)-low + upper_limit-high)
        for k in cutoffs:
            left = sum(max(rise-k, 0) for rise in rises)
            right = upper = lower = 0
            for s in range(low, upper_limit):
                start = inverse(s+k) - n + 1
                end = inverse(s) + 1
                clipped = max(0, min(2*X, end) - max(X, start))
                if s < high:
                    full = max(0, n - (inverse(s+k) - inverse(s)))
                    right += full
                    lower += full - clipped
                else:
                    upper += clipped
            assert left - right == upper - lower
            assert upper + lower <= boundary
            assert sum(max(rise-k-1, 0) for rise in rises) + sum(rise>k for rise in rises) == left
            assert (k > 0 or left == sum(multiplicities.values()))
            overflow += upper
            below += lower
            cases += 1
            digest.update(f"{b} {c} {X} {n} {k} {left} {right} {upper} {lower}\n".encode("ascii"))
    print(f"b={b} c={c} X={X} graph minima={len(values)} levels={high-low} "
          f"lag/threshold cases={cases} upper cells={overflow} lower cells={below} "
          f"sha256={digest.hexdigest()}")
    return len(values), high-low, cases, overflow, below


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The checks require Python assertions.")
    synthetic()
    blocks = [(2, 0, 127), (3, 4, 256), (5, 30, 513), (8, 7, 1025)]
    totals = tuple(map(sum, zip(*(graph(*case) for case in blocks))))
    assert all(totals)
    print("total graph minima, levels, cases, upper and lower boundary cells:", *totals)
