"""Exact finite checks on five primitive Pell centres in the divisor-degree graph."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "square-clusters"))
from check_rational_centres import slots
from check_square_clusters import eligible_outers


class Case(NamedTuple):
    name: str
    b: int
    c: int
    m: int
    n: int
    width: int
    seed: tuple
    unit: tuple


CASES = (
    Case("b2-small", 2, 0, 1, 2, 16384, (1, 1), (3, 2)),
    Case("b2-ties", 2, 0, 1, 2, 524288, (2, 3), (3, 2)),
    Case("b3", 3, 4, 1, 3, 65536, (1, 7), (2, 1)),
    Case("b5", 5, 30, 2, 5, 262144, (7, 38), (9, 4)),
    Case("b8", 8, 7, 3, 7, 1048576, (5, 28), (3, 1)),
)


class Vertex(NamedTuple):
    D: int
    p: int
    M: int
    q: int
    N: int
    product: int
    total: int
    alternative: int


def pell_centre(case):
    b, k, W = case.b, case.m * case.n, case.width
    u, v = case.seed
    a, t = case.unit
    norm = v*v - b*u*u
    assert a*a - b*t*t == 1 and gcd(u, v) == 1
    while u*u < 6*k*(W**5 + 1):
        u, v = a*u + t*v, b*t*u + a*v
    error = Fraction(norm, 4*k) - case.c
    X = u*u // (6*k)
    assert gcd(u, v) == 1 and v*v - b*u*u == norm and 0 < abs(error) < 1
    assert 5*k*X <= u*u < 7*k*X and W**5 <= X
    return u, v, error, X


def prime_divisors(value):
    divisor = 2
    while divisor*divisor <= value:
        if value % divisor == 0:
            yield divisor
            while value % divisor == 0:
                value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        yield value


def check_prime(ell, plus_side, case, u, v, w, z, norm_difference):
    """Recover the scalar beta in the quadratic-order sieve, on both coefficients."""
    m, n = case.m, case.n
    left, right = (2*n*ell, 2*m) if plus_side else (2*n, 2*m*ell)
    assert (m if plus_side else n) % ell != 0 and gcd(left, right) == 2
    assert (w+u) % left == (z+v) % left == 0
    assert (w-u) % right == (z-v) % right == 0
    modulus = 2*m*n*ell
    beta = (1 - right*pow(right//2, -1, left//2)) % modulus
    assert (beta+1) % left == (beta-1) % right == 0
    assert (beta*beta-1) % modulus == 0
    assert (w-beta*u) % modulus == (z-beta*v) % modulus == 0
    assert norm_difference != 0 and norm_difference % modulus == 0


def check_unique_outer(D, U, V, b, c):
    """Give exact bounds forcing every eligible outside pair into two root orders."""
    r, k = U-D, V-b*D
    excess = U*V-D*(b*D+c)
    assert excess >= 0
    # For every rival outer, excess = D*slack + r'*(V'-D), V' >= H(D)/2.
    r_limit = 2*excess // ((b-1)*D+c)
    slack_limit = excess // D
    assert abs(r*k) + r_limit*(r_limit+slack_limit+c) < D
    # The linear coefficient in the product difference must vanish. The same
    # constant term then leaves only (U,V) and the possible (V/b,bU).
    if V % b == 0:
        assert V//b < D or V//b + b*U < (b+1)*D+c
    assert D <= U < V and (b+1)*D+c <= U+V < (b+1)*(D+1)+c


def rounded_sum(case, u, v, D):
    b, c, m, n = case.b, case.c, case.m, case.n
    period = 2*m*n
    w_limit = isqrt(u*u-4*m*n*D)
    z_limit = isqrt(v*v-4*m*n*(b*D+c))
    (pM,) = slots(u, m, n, w_limit-period+1, w_limit)
    (qN,) = slots(v, m, n, z_limit-period+1, z_limit)
    p, M = pM
    q, N = qN
    if p*N == q*M:
        q, N = q-m, N+n
    assert n*p+m*M == u and n*q+m*N == v
    assert 0 < n*p-m*M <= w_limit and 0 < n*q-m*N <= z_limit
    U, V = p*M, q*N
    x, y = sorted((p*N, q*M))
    assert D <= U < V and V >= b*D+c and D <= x < y
    assert x*y == U*V and x+y < (b+1)*D+c <= U+V
    assert (x+y)**2 > 4*D*(b*D+c)
    return x+y


def graph_degrees(rows, case, X):
    """Build every edge by the symmetric tests at K=4 and independently count ties."""
    m, n, W = case.m, case.n, case.width
    neighbors = [set() for _ in rows]
    for i, a in enumerate(rows):
        for j in range(i+1, len(rows)):
            other = rows[j]
            dp, dq = other.p-a.p, other.q-a.q
            assert abs(a.D-other.D) <= 4*W
            assert X*dp*dp <= 16*W*min(a.p, other.p)**2
            if not dp or a.D == other.D:
                continue
            neighbors[i].add(j)
            neighbors[j].add(i)
            assert dp % m == dq % m == 0
            assert other.M-a.M == -n*(dp//m) and other.N-a.N == -n*(dq//m)
            assert gcd(abs(dp), abs(other.M-a.M)) == abs(dp//m)

    by_site = Counter(v.D for v in rows)
    by_mark = Counter(v.p for v in rows)
    by_both = Counter((v.D, v.p) for v in rows)
    degrees = [len(adjacent) for adjacent in neighbors]
    for i, v in enumerate(rows):
        expected = len(rows)-by_site[v.D]-by_mark[v.p]+by_both[v.D, v.p]
        assert degrees[i] == expected and expected >= 2
        first = rows[min(neighbors[i])]
        a, b = first.p-v.p, first.q-v.q
        assert any(a*(rows[j].q-v.q) != b*(rows[j].p-v.p) for j in neighbors[i])
    reached, pending = {0}, [0]
    while pending:
        unseen = neighbors[pending.pop()]-reached
        reached.update(unseen)
        pending.extend(unseen)
    assert len(reached) == len(rows)

    histogram = Counter(degrees)
    tail = [0] * (max(degrees)+2)
    for L in range(max(degrees), 0, -1):
        tail[L] = tail[L+1]+histogram[L]
    moments = tuple(sum(d**s for d in degrees) for s in (1, 2, 3))
    for s, direct in enumerate(moments, 1):
        assert direct == sum((L**s-(L-1)**s)*tail[L] for L in range(1, len(tail)))
    tied_sites = sum(x*(x-1)//2 for x in by_site.values())
    tied_marks = sum(x*(x-1)//2 for x in by_mark.values())
    assert max(by_both.values()) == 1 and moments[0] % 2 == 0
    assert moments[0]//2+tied_sites+tied_marks == len(rows)*(len(rows)-1)//2
    assert tied_marks and (case.name != "b2-ties" or tied_sites > 0)
    return degrees, tail, moments, tied_sites, tied_marks


def check_case(case, requested_probes, signature):
    b, c, m, n, W = case.b, case.c, case.m, case.n, case.width
    k = m*n
    u, v, error, X = pell_centre(case)
    # rho_0=1/2. Closed square-root bounds are rounded exactly.
    p_slots = slots(u, m, n, isqrt((k*W-1)//(256*b))+1, isqrt(k*W//(64*b)))
    q_slots = slots(v, m, n, isqrt((k*W-1)//4)+1, isqrt(k*W))
    assert gcd(m, n) == 1 and n >= 2*m and len(p_slots) >= 2 and len(q_slots) >= 2
    prime_checks = [0, 0]
    largest_prime = 0
    physical = set()
    rows = []
    for p, M in p_slots:
        for q, N in q_slots:
            w, z = n*p-m*M, n*q-m*N
            U, V = p*M, q*N
            norm_difference = v*v-b*u*u-(z*z-b*w*w)
            assert n*p+m*M == u and n*q+m*N == v
            assert norm_difference == 4*k*(V-b*U) < 0
            divisors = gcd(p, q), gcd(M, N)
            for side, divisor in enumerate(divisors):
                for ell in prime_divisors(divisor):
                    check_prime(ell, side == 0, case, u, v, w, z, norm_difference)
                    prime_checks[side] += 1
                    largest_prime = max(largest_prime, ell)
            if divisors != (1, 1):
                continue
            D = (U+V-c)//(b+1)
            x, y = sorted((p*N, q*M))
            total = x+y
            assert X <= D < 2*X and D <= x < y and x*y == U*V
            assert total < (b+1)*D+c and total <= isqrt(4*D*(b*D+c))+W
            check_unique_outer(D, U, V, b, c)
            assert p < M and p == min(U//gcd(U, f) for f in (x, y))
            assert p**4 >= X and p*p <= X and (U*V, total) not in physical
            physical.add((U*V, total))
            alternative = rounded_sum(case, u, v, D)
            assert 1000*(total-alternative) >= W
            rows.append(Vertex(D, p, M, q, N, U*V, total, alternative))

    rows.sort()
    assert len(rows) >= 3 and min(prime_checks) > 0
    count = len(rows) if requested_probes is None else min(len(rows), requested_probes)
    probes = [i*(len(rows)-1)//max(count-1, 1) for i in range(count)]
    assert len(set(probes)) == count
    for i in probes:
        row = rows[i]
        D = row.D
        actual = eligible_outers(row.product, (b+1)*D+c, D)
        assert actual == [(row.p*row.M, row.q*row.N)]
        assert not eligible_outers(row.product, (b+1)*(D+1)+c, D+1)
    degrees, tail, moments, tied_sites, tied_marks = graph_degrees(rows, case, X)
    for row, degree in zip(rows, degrees):
        signature.update(f"{case.name} {row} {degree}\n".encode("ascii"))
    mid = (min(degrees)+max(degrees))//2
    saving = min(row.total-row.alternative for row in rows)
    print(f"{case.name} b={b} c={c} (m,n)=({m},{n}) W={W} e={error} "
          f"grid={len(p_slots)}x{len(q_slots)} vertices={len(rows)} probes={count} "
          f"saving_min={saving} prime_checks={prime_checks[0]}/{prime_checks[1]} "
          f"max_prime={largest_prime} tied_D/d={tied_sites}/{tied_marks} "
          f"degree={min(degrees)}..{max(degrees)} T({mid})={tail[mid]} "
          f"moments={','.join(map(str, moments))}")
    return len(p_slots)*len(q_slots), len(rows), count, sum(prime_checks), moments[0]//2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=[c.name for c in CASES], action="append",
                        help="select a named centre, repeatable (default: all five)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--outer-probes", type=int, default=6, metavar="N",
                      help="enumerate all outside factors at D and D+1 on N evenly spaced rows per centre")
    mode.add_argument("--all-outers", action="store_true",
                      help="enumerate the outside factors on every surviving row")
    options = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if options.outer_probes < 1:
        parser.error("--outer-probes must be positive")
    signature = sha256()
    selected = [c for c in CASES if options.case is None or c.name in options.case]
    results = [check_case(c, None if options.all_outers else options.outer_probes, signature)
               for c in selected]
    raw, physical, probes, primes, edges = map(sum, zip(*results))
    print(f"Totals: centres={len(selected)} raw_slots={raw} vertices={physical} "
          f"direct_probes={probes} prime_incidences={primes} edges={edges} "
          f"rank_two_vertices={physical} sha256={signature.hexdigest()}")


if __name__ == "__main__":
    main()
