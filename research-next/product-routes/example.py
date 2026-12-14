"""Find an illustrative path, then compare with the literal Lean witnesses.
The search is deterministic. No minimality or optimality is certified.
Run with Python 3.10+ from any directory. See RouteExample.lean.
"""
from math import isqrt
from pathlib import Path


def path(a, b, L):
    # Starting sums are restricted to 4L times an integer.
    # At each step try the largest admissible multiples of 8L first.
    tail = 6 * a + 30
    for start in range((2 * a // (4 * L) + 1) * 4 * L, tail, 4 * L):
        s = start
        run = []
        while s < tail:
            square = (s - 2 * a)**2
            lo = max(8 * L, ((b - 4) * square + 4 * a * b - 1) // (4 * a * b))
            hi = (square - 1) // (4 * a)
            chosen = None
            for j in range(hi // (8 * L) * (8 * L), lo - 1, -8 * L):
                for u in range(a, s // 2):
                    # Solve x(s-x) = u(s+j-u) for the smaller inner factor.
                    disc = s * s - 4 * u * (s + j - u)
                    if disc > 0 and isqrt(disc)**2 == disc:
                        x = (s - isqrt(disc)) // 2
                        chosen = s, j, x, s - x, u, s + j - u
                        break
                if chosen:
                    break
            if not chosen:
                break
            run.append(chosen)
            s += chosen[1]
        if s >= tail:
            return run
    return []


def check(path_data):
    source = Path(__file__).with_name("RouteExample.lean").read_text(encoding="utf8")
    current = 392
    for s, j, x, y, u, v in path_data:
        if not (s == current < 6 * 144 + 30 and 0 < j and j % 8 == 0 and
                144 <= x < y and 144 <= u < v and x + y == s and
                u + v == s + j and x * y == u * v and
                3 * (s - 288)**2 <= 16 * 144 * j < 4 * (s - 288)**2):
            raise ValueError((s, j))
        fragments = (f"Good 144 16 {s} {j}", f"⟨{x},{y},by decide", f"⟨{u},{v},by decide")
        if not all(f in source for f in fragments):
            raise ValueError("disagreement with Lean witnesses")
        current += j
        print(f"{s:4} + {j:3} = {current:4}    {x} * {y} = {u} * {v}")
    if current != 1120 or len(path_data) != 7:
        raise ValueError("unexpected end of path")
    print("PASS seven equal products, ordered factors, lattice and speed bounds.")


if __name__ == "__main__":
    check(path(144, 16, 1))
