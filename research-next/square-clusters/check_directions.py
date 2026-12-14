"""Integer checks for the primitive directions in nearby-divisors.tex."""

from collections import defaultdict
from dataclasses import dataclass
from math import gcd, isqrt


@dataclass(frozen=True)
class Terminal:
    D: int
    p: int
    q: int
    M: int
    N: int


def ceil_div(a, b):
    return -((-a) // b)


def radius(first_factor, X, W, multiple):
    """Integer radius for multiple * first_factor * sqrt(W/X)."""
    return isqrt(multiple**2 * first_factor**2 * W // X)


def terminal_tuples(X, b, c, W):
    """Enumerate the stated finite box, with exact sector and gap tests."""
    p_min = isqrt(isqrt(X))
    p_min += p_min**4 < X
    for p in range(p_min, isqrt(4 * X) + 1):
        centre = isqrt(b * p**2)
        padding = radius(p, X, W, 3) + 2
        for q in range(max(1, centre - padding), centre + padding + 1):
            if gcd(p, q) != 1:
                continue
            # |q/p - sqrt(b)| <= 3 sqrt(W/X)
            lhs = X * (q**2 + b * p**2) - 9 * W * p**2
            if lhs > 0 and lhs**2 > 4 * X**2 * b * p**2 * q**2:
                continue
            for M in range(X // p, (2 * X + 10 * W) // p + 1):
                U = p * M
                for N in range(ceil_div(b * U - 12 * W, q),
                               (b * U + 12 * W) // q + 1):
                    V = q * N
                    D = min(U, (U + V - c) // (b + 1))
                    if not X <= D < 2 * X or U >= V:
                        continue
                    x, y = sorted((q * M, p * N))
                    s = x + y
                    if x < D or x == y or s >= (b + 1) * D + c:
                        continue
                    if s > W and (s - W)**2 > 4 * D * (b * D + c):
                        continue
                    assert s < (b + 1) * D + c <= U + V
                    assert U == D or U + V < (b + 1) * (D + 1) + c
                    yield Terminal(D, p, q, M, N)


def compare_side(terminal, on_U, X, b, W):
    """Count every comparison with first offset <= 2 delta p and product offset <= W."""
    p, q, M, N = terminal.p, terminal.q, terminal.M, terminal.N
    A, B = (p, M) if on_U else (q, N)
    bound = radius(A, X, W, 2)
    comparisons = []
    for other_A in range(max(1, A - bound), A + bound + 1):
        if other_A == A:
            continue
        for other_B in range(ceil_div(A * B - W, other_A),
                             (A * B + W) // other_A + 1):
            first_step = other_A - A
            second_step = B - other_B
            assert first_step * second_step > 0
            d, e = abs(first_step), abs(second_step)
            t = gcd(d, e)
            m, n = d // t, e // t
            k = m * n
            signed_t = t if first_step > 0 else -t
            assert (A + signed_t * m, B - signed_t * n) == (other_A, other_B)
            assert t**2 * k == d * e
            assert t * abs(n * A - m * B) <= abs(A * B - other_A * other_B) + d * e

            u, w = n * p + m * M, n * p - m * M
            v, w_prime = n * q + m * N, n * q - m * N
            assert v**2 - b * u**2 == w_prime**2 - b * w**2 + 4 * k * (q * N - b * p * M)
            assert (u + w) % (2 * n) == (u - w) % (2 * m) == 0
            assert (v + w_prime) % (2 * n) == (v - w_prime) % (2 * m) == 0
            assert (2 * m) * (2 * n) // gcd(2 * m, 2 * n) == 2 * k
            assert ((u + w) // (2 * n), (u - w) // (2 * m)) == (p, M)
            assert ((v + w_prime) // (2 * n), (v - w_prime) // (2 * m)) == (q, N)
            comparisons.append((d, e, signed_t))
    return comparisons


def check_determinant(terminal, chord_u, chord_v):
    """Use the exact finite bound for the cross determinant's numerator."""
    p, q, M, N = terminal.p, terminal.q, terminal.M, terminal.N
    d1, e1, t1 = chord_u
    d2, e2, t2 = chord_v
    determinant = d1 * e2 - d2 * e1
    numerator = (d1 * d2 * abs(p * N - q * M)
                 + d1 * p * abs(q * e2 - d2 * N)
                 + d2 * q * abs(p * e1 - d1 * M))
    assert abs(determinant) * p * q <= numerator
    if numerator < p * q:
        assert determinant == 0
    if determinant == 0:
        assert (d1 // abs(t1), e1 // abs(t1)) == (d2 // abs(t2), e2 // abs(t2))
    return numerator < p * q


def signed_chord(A, B, other_A, other_B):
    if (A, B) == (other_A, other_B):
        return 0, 0, 0
    d, e = other_A - A, B - other_B
    if d * e <= 0:
        return None
    t = gcd(d, e)
    return abs(d), abs(e), t if d > 0 else -t


def check_pair_reconstruction(row, other, b, c):
    """Recover the second terminal when the finite directions are parallel."""
    u_chord = signed_chord(row.p, row.M, other.p, other.M)
    v_chord = signed_chord(row.q, row.N, other.q, other.N)
    if u_chord is None or v_chord is None:
        return False
    d1, e1, t1 = u_chord
    d2, e2, t2 = v_chord
    if d1 and d2:
        check_determinant(row, u_chord, v_chord)
    if d1 * e2 != d2 * e1:
        return False
    d, e, t = max((u_chord, v_chord), key=lambda chord: abs(chord[2]))
    assert t and min(abs(t1), abs(t2)) <= abs(t)
    m, n = d // abs(t), e // abs(t)
    p, M = row.p + t1 * m, row.M - t1 * n
    q, N = row.q + t2 * m, row.N - t2 * n
    new_cutoff = min(p * M, (p * M + q * N - c) // (b + 1))
    assert Terminal(new_cutoff, p, q, M, N) == other
    return True


def run_block(X, b, c, W):
    rows = list(terminal_tuples(X, b, c, W))
    assert len(rows) == len(set(rows))
    with_u = with_v = incidences = signed_negative = paired = forced_parallel = 0
    for row in rows:
        u_chords = compare_side(row, True, X, b, W)
        v_chords = compare_side(row, False, X, b, W)
        with_u += bool(u_chords)
        with_v += bool(v_chords)
        incidences += len(u_chords) + len(v_chords)
        signed_negative += sum(t < 0 for _, _, t in u_chords + v_chords)
        for chord_u in u_chords:
            for chord_v in v_chords:
                paired += 1
                forced_parallel += check_determinant(row, chord_u, chord_v)

    # Unordered pairs in the enumerated box satisfying both exact inequalities
    # 0 < |D-D'| <= W and |p-p'| <= max(p,p') sqrt(W/X).
    seen = defaultdict(list)
    nearby_pairs = recovered_pairs = 0
    for row in rows:
        for D in range(row.D - W, row.D + W + 1):
            if D == row.D:
                continue
            for other in seen[D]:
                if X * (row.p - other.p)**2 > W * max(row.p, other.p)**2:
                    continue
                assert (row.p, row.M, row.q, row.N) != (other.p, other.M, other.q, other.N)
                nearby_pairs += 1
                recovered_pairs += check_pair_reconstruction(row, other, b, c)
        seen[row.D].append(row)
    assert 0 < signed_negative < incidences and 0 < forced_parallel <= paired
    assert 0 < recovered_pairs <= nearby_pairs
    print(f"X={X} b={b} c={c} W={W} terminals={len(rows)} "
          f"U_chord={with_u} V_chord={with_v} incidences={incidences} "
          f"negative={signed_negative} two_side={paired} "
          f"forced_parallel={forced_parallel} nearby_terminal_pairs={nearby_pairs} "
          f"parallel_pair_reconstructions={recovered_pairs}")
    return len(rows), with_u, with_v, nearby_pairs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer verification requires enabled assertions. Run without -O.")
    for parameters, expected in [
        ((1024, 2, 0, 4), (1597, 1239, 1493, 590)),
        ((1200, 5, 30, 5), (1738, 1494, 1638, 686)),
        ((2401, 8, 7, 6), (3613, 2706, 3361, 1330)),
    ]:
        observed = run_block(*parameters)
        assert observed == expected
