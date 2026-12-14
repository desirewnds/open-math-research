"""Finite checks of the horizontal and vertical sampling identities."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def block(b, c, X):
    scale = 8
    R = [isqrt(4 * scale * scale * a * (b*a+c)) for a in range(2*X+1)]
    values = {}
    for a in range(X // 2, 2 * X + 1):
        edge = first_crossing(a, b, c)
        assert edge is not None
        values[a] = edge[0]
    assert all(values[a] <= values[a+1] for a in range(X // 2, 2*X))
    jumps = [a for a in range(X, 2 * X) if values[a] < values[a+1]]
    levels = range(values[X], values[2*X])
    vertical = []
    a = X
    for level in levels:
        while values[a+1] <= level:
            a += 1
        assert values[a] <= level < values[a+1]
        vertical.append(scale*level - R[a])
    differences = {a: scale*values[a] - R[a] for a in range(X, 2*X+1)}
    starts = []
    for a in jumps:
        start = a
        while values[start-1] == values[a]:
            start -= 1
        starts.append(start)
    assert sum(a-start+1 for a, start in zip(jumps, starts)) == jumps[-1] - starts[0] + 1
    assert sum(values[a+1]-values[a] for a in jumps) == len(levels)
    # A rational threshold on this grid has exactly the same strict indicator
    # for R and floor(scale*R)/scale. The latter also gives exact telescoping.
    digest = sha256()
    limits = range(-scale, max(max(differences.values()), max(vertical)) + scale + 1)
    for threshold in limits:
        up = down = weighted_count = 0
        for a in range(X, 2*X):
            old, new = differences[a], differences[a+1]
            rise = scale*(values[a+1]-values[a])
            pos = lambda y: max(0, y-threshold)
            up += pos(old+rise)-pos(old)
            down += pos(old+rise)-pos(new)
            weighted_count += (R[a+1]-R[a]) * (new > threshold)
            t = scale*values[a]-threshold
            assert (old > threshold) == (t > 0 and t*t > 4*scale*scale*a*(b*a+c))
        vertical_count = sum(y > threshold for y in vertical)
        assert up-down == max(0, differences[2*X]-threshold)-max(0, differences[X]-threshold)
        assert abs(up-scale*vertical_count) <= scale*len(jumps)
        max_step = max(R[a+1]-R[a] for a in range(X, 2*X))
        assert abs(down-weighted_count) <= (len(jumps)+1)*max_step
        digest.update(f"{threshold} {up} {down} {weighted_count} {vertical_count}\n".encode("ascii"))
    print(f"b={b} c={c} X={X} jumps={len(jumps)} levels={len(levels)} "
          f"thresholds={len(limits)} sha256={digest.hexdigest()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for arguments in ((2, 0, 129), (3, 4, 251), (5, 30, 383), (8, 7, 514)):
        block(*arguments)
