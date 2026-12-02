"""Generate or stream-verify an explicit path for a=10^10. Python 3, standard library."""

import argparse
from array import array
from collections import deque
from hashlib import sha256
from math import gcd, isqrt
import sys


A = 10**10
START = 690803
BRIDGE = 1037134
RAY_PARAMETERS = range(1200, 2101)
TAIL_P = 1362


def pairs(p, u, t, v):
    x, y = sorted((p * (t + v), (p + u) * t))
    return x, y, p * t, (p + u) * (t + v)


def prefix():
    """Find a path inside a fixed narrow window, keeping one rectangle per edge."""
    low, high = START, BRIDGE - 1
    max_jump = high * high // (4 * A)
    span = high - low + 1
    size = span + max_jump
    forward = array("I", [0]) * size
    backward = array("I", [0]) * size
    codes = [array("I", [0]) * span for _ in range(max_jump + 1)]
    for u in range(1, isqrt(max_jump) + 1):
        for v in range(u, max_jump // u + 1):
            j = u * v
            bit = 1 << j
            table = codes[j]
            for p in range((A * u + high - 1) // high, high // v + 1):
                if gcd(p, u) != 1:
                    continue
                step = 2 * p + u
                first = max((A + p - 1) // p, (2 * A + low - p * v + step - 1) // step)
                last = (2 * A + high - p * v) // step
                for t in range(first, last + 1):
                    k = step * t + p * v - 2 * A - low
                    if p * v != t * u and not table[k]:
                        table[k] = 8 * p + u
                        forward[k] |= bit
                        backward[k + j] |= bit
    queue = deque([0])
    parent = array("b", [0]) * size
    parent[0] = 127
    while queue:
        k = queue.popleft()
        if k >= span:
            break
        for mask, sign in ((forward[k], 1), (backward[k], -1)):
            while mask:
                bit = mask & -mask
                mask -= bit
                delta = sign * (bit.bit_length() - 1)
                child = k + delta
                if not parent[child]:
                    parent[child] = -delta
                    queue.append(child)
    else:
        raise ValueError("no bridge found")
    path = []
    while k:
        previous = k + parent[k]
        j = abs(k - previous)
        base = min(previous, k)
        p, u = divmod(codes[j][base], 8)
        v = j // u
        t = (2 * A + low + base - p * v) // (2 * p + u)
        x, y, z, w = pairs(p, u, t, v)
        path.append((x, y, z, w) if previous < k else (z, w, x, y))
        k = previous
    return reversed(path)


def ray(s):
    """Recognize s = (2p+1)d+p^2 with pd>=a and d>p(p+1)."""
    for p in RAY_PARAMETERS:
        d, r = divmod(s - p * p, 2 * p + 1)
        if r == 0 and p * d >= A and d > p * (p + 1):
            return p, d
    return None


def next_up(s, ceilings):
    """Prefer long moves at p near 2a/(s-2a); every proposed move supplies its factors."""
    d = s - 2 * A
    center = max(1, 2 * A // d)
    target = max(1, d * d // (8 * A))
    best = (0, 0, 0)
    for begin, end in ((center * 3 // 4, center * 3 // 2),
                       (max(1, (A + d - 1) // d), d + 1)):
        for p in range(max(1, begin), end):
            h = ceilings[p] if p < len(ceilings) else (A + p - 1) // p
            t = h + (s - h) % p
            v = (s - (2 * p + 1) * t) // p
            if p * v == t:
                t += p
                v -= 2 * p + 1
            if v >= target:
                return pairs(p, 1, t, v)
            if v > best[0]:
                best = v, p, t
        if best[0]:
            v, p, t = best
            return pairs(p, 1, t, v)
    raise ValueError(f"no positive move from {s}")


def generate():
    s = 2 * A + START
    for row in prefix():
        yield row
        s = row[2] + row[3]
    ceilings = [0] + [(A + p - 1) // p for p in range(1, 3 * A // BRIDGE + 2)]
    first_ray = min((2 * p + 1) * max((A + p - 1) // p, p * (p + 1) + 1) + p * p
                    for p in RAY_PARAMETERS)
    h = (A + TAIL_P - 1) // TAIL_P
    unconditional = (2 * TAIL_P + 1) * (h + TAIL_P - 1) + 1
    while s < unconditional and (s < first_ray or ray(s) is None):
        row = next_up(s, ceilings)
        yield row
        s = row[2] + row[3]


def verify(rows):
    """Independent of generation. Consume only the two actual factor pairs per move."""
    s = 2 * A + START
    digest = sha256()
    count = downward = 0
    bridge_at = bridge_s = None
    for x, y, z, w in rows:
        if min(x, z) < A or x >= y or z >= w or x * y != z * w:
            raise ValueError(f"illegal factor pairs at move {count+1}")
        after = z + w
        if x + y != s or after == s:
            raise ValueError(f"disconnected or stationary move {count+1}")
        digest.update(f"{x} {y} {z} {w}\n".encode("ascii"))
        count += 1
        downward += after < s
        s = after
        if bridge_at is None and s >= 2 * A + BRIDGE:
            bridge_at, bridge_s = count, s
    # The final check independently verifies the inequalities for an infinite ray.
    for p in range(1, 2500):
        d, r = divmod(s - p * p, 2 * p + 1)
        if r == 0 and p * d >= A and d > p * (p + 1):
            tail = f"p={p}, d={d}, s=(2p+1)d+p^2"
            break
    else:
        p = TAIL_P
        h = (A + p - 1) // p
        if h < p * (2 * p + 2) or s < (2 * p + 1) * (h + p - 1) + 1:
            raise ValueError(f"endpoint {s} lacks the required continuation")
        tail = f"all-upward bound at p={p}, h={h}"
    return "\n".join((f"start {2*A+START}", f"steps {count}", f"downward {downward}",
                      f"bridge step {bridge_at}, sum {bridge_s}", f"end {s}", f"tail {tail}",
                      f"SHA-256 of canonical four-factor rows {digest.hexdigest()}"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true", help="write the four factors for every step")
    mode.add_argument("--verify", action="store_true", help="read and verify four-factor rows from stdin")
    args = parser.parse_args()
    if args.emit:
        for row in generate():
            print(*row)
    else:
        rows = (map(int, line.split()) for line in sys.stdin) if args.verify else generate()
        print(verify(rows))


if __name__ == "__main__":
    main()
