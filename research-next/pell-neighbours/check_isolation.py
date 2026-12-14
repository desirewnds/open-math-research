"""Finite exact checks for the signed collision sieve and the isolation implication.

Run with python -B check_isolation.py. All windows use exact rational arithmetic.
An incidence is keyed by (product, inner sum); the graph retains every outer pair.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import gcd, isqrt
from typing import NamedTuple


class Edge(NamedTuple):
    u: int
    v: int
    x: int
    y: int

    @property
    def key(self):
        return self.x * self.y, self.x + self.y


def digest_row(digest, *values):
    digest.update((" ".join(map(str, values)) + "\n").encode("ascii"))


def sum_cap(a, b, c, width):
    n, d = width.as_integer_ratio()
    return (isqrt(4 * a * (b*a+c) * d*d) + n) // d


def inner_edge(u, v, s):
    gap_squared = s*s - 4*u*v
    if gap_squared <= 0:
        return None
    gap = isqrt(gap_squared)
    if gap*gap == gap_squared and (s-gap) % 2 == 0:
        return Edge(u, v, (s-gap)//2, (s+gap)//2)
    return None


@lru_cache(maxsize=8192)
def graph(a, b, c, cap):
    """All graph edges through the integer ceiling, without using a slope or label."""
    target = (b+1)*a+c
    cap = min(cap, target-1)
    if cap <= isqrt(4*a*(b*a+c)):
        return ()
    largest = (cap*cap-1)//4
    edges = []
    u = a
    while 2*u < target and u*(target-u) <= largest:
        for v in range(target-u, largest//u+1):
            for s in range(isqrt(4*u*v)+1, cap+1):
                edge = inner_edge(u, v, s)
                if edge and a <= edge.x:
                    assert a <= u < v and a <= edge.x < edge.y
                    assert u*v == edge.x*edge.y and s < target <= u+v
                    edges.append(edge)
        u += 1
    return tuple(edges)


def signed_box(a, b, s, radius):
    """Every integral second representation, without a graph constraint at a."""
    assert 0 < a-radius and a+radius < b*a-radius and s-radius > 0
    for u in range(a-radius, a+radius+1):
        for v in range(b*a-radius, b*a+radius+1):
            for new_sum in range(max(s-radius, isqrt(4*u*v)+1), s+radius+1):
                edge = inner_edge(u, v, new_sum)
                if edge:
                    yield edge


def forms(b, r, k, R, K, ell):
    # Descending powers of q in the homogeneous polynomials in (q,p).
    return (r-R, ell, k-K), (b*r-K, b*ell, b*k-b*b*R)


def quadratic(coefficients, p, q):
    high, middle, low = coefficients
    return high*q*q + middle*q*p + low*p*p


def collision(b, p, q, r, k, R, K, ell):
    D, T = q*q-b*p*p, p*q
    E = (q*q+b*p*p)*(r*q*q+k*p*p+ell*T) - 2*T*T*(K+b*R)
    f1, f2 = forms(b, r, k, R, K, ell)
    J = 4*T*T * quadratic(f1, p, q) * quadratic(f2, p, q)
    return D, T, E, J


def polynomial_checks():
    evaluations = identical = reflected = 0
    for b in (2, 3, 5, 8):
        for r, k, R, K, ell in product(range(-2, 3), repeat=5):
            f1, f2 = forms(b, r, k, R, K, ell)
            same = (r, k) == (R, K)
            mirror = (b*r, k) == (K, b*R)
            assert (not any(f1)) == (ell == 0 and same)
            assert (not any(f2)) == (ell == 0 and mirror)
            same_polynomial = (b*r+k, r*k) == (b*R+K, R*K)
            assert (ell == 0 and same_polynomial) == (not any(f1) or not any(f2))
            identical += ell == 0 and same
            reflected += ell == 0 and mirror and not same
            for p, q, a in ((3, 4, -13), (2, 5, 0), (5, 7, 31)):
                D, T, E, J = collision(b, p, q, r, k, R, K, ell)
                # Compute T^2 times the second squared difference from factor sums.
                scaled_sum = (a+r)*q*q + (b*a+k)*p*p + ell*T
                scaled_gap = scaled_sum**2 - 4*T*T*(a+R)*(b*a+K)
                assert (D*D*a+E)**2 - D*D*scaled_gap == J
                evaluations += 1
    print(f"signed polynomial evaluations={evaluations} identical={identical} "
          f"nonidentical reflections={reflected}")


def box_oracle_checks():
    raw = physical = 0
    digest = sha256()
    for a, b, s, radius in ((20, 2, 58, 3), (26, 2, 75, 4),
                            (54, 5, 255, 31), (91, 3, 319, 5)):
        # Independent enumeration starts from all physical inner pairs. Only
        # exact division recovers the allowed outer representations.
        direct = set()
        for total in range(s-radius, s+radius+1):
            for x in range(1, (total-1)//2+1):
                y = total-x
                for u in range(a-radius, a+radius+1):
                    v, remainder = divmod(x*y, u)
                    if remainder == 0 and abs(v-b*a) <= radius:
                        direct.add(Edge(u, v, x, y))
        generated = set(signed_box(a, b, s, radius))
        assert generated == direct
        if a == 54:
            witnesses = {Edge(54, 300, 120, 135), Edge(54, 301, 126, 129)}
            assert witnesses <= direct and witnesses <= set(graph(a, b, 30, s))
        for edge in sorted(direct):
            digest_row(digest, a, b, s, *edge)
        raw += len(direct)
        physical += len({edge.key for edge in direct})
    print(f"signed box vs inner-factor division: 4 boxes, representations={raw} "
          f"physical pairs={physical} sha256={digest.hexdigest()}")


@lru_cache(maxsize=1024)
def prime_factors(n):
    factors = Counter()
    divisor = 2
    while divisor*divisor <= n:
        while n % divisor == 0:
            n //= divisor
            factors[divisor] += 1
        divisor = 3 if divisor == 2 else divisor+2
    if n > 1:
        factors[n] += 1
    return factors


def endpoint(first, a, b, c):
    """Maximize the outer cutoff over all positive unequal factorizations."""
    value = first.u*first.v
    upper = (isqrt(c*c+4*b*value)-c)//(2*b)
    # P >= t(bt+c) is necessary, and equality realizes the upper endpoint.
    if a == upper or value == upper*(b*upper+c):
        return upper
    divisors = [1]
    for prime, exponent in (prime_factors(first.u) + prime_factors(first.v)).items():
        divisors = [d * prime**e for d in divisors for e in range(exponent+1)]
    return max(min(u, max(0, u+value//u-c)//(b+1)) for u in divisors if u*u < value)


def check_translation(a, t, b, first, second, counts, examples):
    r, k = first.u-a, first.v-b*a
    lag = t-a
    R = second.u-t+lag
    K = second.v-b*t+b*lag
    ell = second.x+second.y-first.x-first.y
    assert (a+R, b*a+K) == (second.u, second.v)
    f1, f2 = forms(b, r, k, R, K, ell)
    if not any(f1) or not any(f2):
        assert first.key == second.key
    if not any(f2) and (r, k) != (R, K):
        counts["reflections"] += 1
    if first.key != second.key:
        counts["equal_sum_distinct_products"] += ell == 0
        counts["equal_product_distinct_sums"] += first.key[0] == second.key[0]
    counts["negative_lags" if lag < 0 else "positive_lags" if lag else "zero_lags"] += 1
    counts["negative_r"] += R < 0
    counts["negative_k"] += K < 0
    counts["negative_ell"] += ell < 0
    left_p = first.u//gcd(first.u, first.x)
    right_p = first.u//gcd(first.u, first.y)
    if first.v != b*first.u:
        assert first.u % (left_p*right_p) == 0
    for factor in (first.x, first.y):
        divisor = gcd(first.u, factor)
        p, q = first.u//divisor, factor//divisor
        assert first.v % q == 0 and gcd(p, q) == 1 and (k-b*r) % gcd(q, b) == 0
        if first.v == b*first.u:
            assert first.u % (p*q//gcd(q, b)) == 0
        D, T, E, J = collision(b, p, q, r, k, R, K, ell)
        assert (D*D*a+E)**2 - (D*T*(second.y-second.x))**2 == J
        counts["oriented_identities"] += 1
        if J and first.key != second.key:
            direction = (lag > 0) - (lag < 0)
            examples.setdefault(direction, (a, b, p, q, r, k, R, K, ell))


def threshold_checks():
    """At the irrational width w=2*sqrt(b), compare by squaring exactly."""
    incidences = 0
    for b, c in ((2, 0), (3, 4), (5, 30)):
        for a in range(128, 256):
            base = 4*a*(b*a+c)
            cap = isqrt(base)+isqrt(4*b)+1
            excess = cap*cap-base-4*b
            if excess > 0 and excess*excess > 16*b*base:
                cap -= 1
            rows = {edge.key: edge for edge in graph(a, b, c, cap)}
            for edge in rows.values():
                assert endpoint(edge, a, b, c) == a
            incidences += len(rows)
    assert incidences > 0
    print(f"exact endpoint at w=2*sqrt(b): 384 parameters, {incidences} physical incidences")


def isolation_block(b, c, begin, length, w, V, radius, counts, examples):
    block = Counter()
    block["parameters"] = length
    digest = sha256()
    days = int(V)
    for a in range(begin, begin+length):
        anchor = graph(a, b, c, sum_cap(a, b, c, w))
        by_key = defaultdict(list)
        for first in anchor:
            by_key[first.key].append(first)
        block["hit_parameters"] += bool(by_key)
        for key, first_edges in sorted(by_key.items()):
            value, s = key
            D = endpoint(first_edges[0], a, b, c)
            assert D >= a and 4*D*(b*D+c) < s*s
            assert 4*b*(D-a)**2*w.denominator**2 < w.numerator**2
            if w*w <= 4*b:
                assert D == a
            assert s < (b+1)*(a-days)+c and D+1 <= a+days
            block["incidences"] += 1
            block["extended_endpoints"] += D > a
            threats = {(a, edge) for edge in anchor if edge.key != key}
            unique = len(by_key) == 1
            before = True
            terminal = {edge for edge in graph(D, b, c, s) if edge.key == key}
            assert terminal
            for t in range(a-days, D+1):
                edges = graph(t, b, c, s)
                same = {edge for edge in edges if edge.key == key}
                assert terminal <= same
                for first in first_edges:
                    for other in sorted(same):
                        check_translation(a, t, b, first, other, counts, examples)
                lower = [edge for edge in edges if edge.key[1] < s]
                before = before and not lower
                threats.update((t, edge) for edge in lower)
            after = True
            for t in range(D+1, a+days+1):
                edges = graph(t, b, c, sum_cap(t, b, c, V))
                assert all(edge.key != key for edge in edges)
                after = after and not edges
                threats.update((t, edge) for edge in edges)
            jump_edges = graph(D+1, b, c, s+int(V))
            assert all(edge.key != key for edge in jump_edges)
            threats.update((D+1, edge) for edge in jump_edges)
            conclusions = unique and before and after and not jump_edges
            assert conclusions == (not threats)
            block["conclusions"] += conclusions
            block["unique_fail"] += not unique
            block["before_fail"] += not before
            block["after_fail"] += not after
            block["jump_fail"] += bool(jump_edges)
            for t, other in sorted(threats):
                # Check the translated labels of each genuine graph obstruction
                # against an explicit radius fixed before searching this block.
                assert max(abs(other.u-a), abs(other.v-b*a), abs(other.key[1]-s)) <= radius
                for first in first_edges:
                    check_translation(a, t, b, first, other, counts, examples)
            # This search also allows pairs that never cross at the anchor.
            competitor = next((edge for edge in signed_box(a, b, s, radius)
                               if edge.key != key), None)
            if competitor is None:
                assert conclusions
                block["box_isolated"] += 1
                block["isolated_extended"] += D > a
            else:
                assert competitor.key[0] == competitor.u*competitor.v
            digest_row(digest, a, value, s, D, int(unique), int(before), int(after),
                       int(not jump_edges), int(competitor is None))
    for name, amount in block.items():
        counts[name] += amount
    print(f"b={b} c={c} a=[{begin},{begin+length}) w={w} V={V} radius={radius} "
          f"hits={block['hit_parameters']} pairs={block['incidences']} "
          f"D>a={block['extended_endpoints']} conclusions={block['conclusions']} "
          f"box-isolated={block['box_isolated']} sha256={digest.hexdigest()}")
    return digest.hexdigest()


def residue_checks(examples):
    fields = (13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)
    equations = direction_tests = local_tests = joint_tests = 0
    for prime in fields:
        squares = Counter(z*z % prime for z in range(prime))
        for J in range(1, prime):
            multiplicities = [squares[(u*u-J) % prime] for u in range(prime)]
            assert sum(multiplicities) == prime-1
            failures = multiplicities.count(0)
            assert 2*failures == prime+1-squares[J]
            equations += 1
    assert set(examples) == {-1, 0, 1}
    for a, b, p, q, r, k, R, K, ell in examples.values():
        D, T, E, J = collision(b, p, q, r, k, R, K, ell)
        f1, f2 = forms(b, r, k, R, K, ell)
        step = T//gcd(q, b)
        centers = {}
        for prime in fields:
            if D*T*J % prime == 0:
                continue
            def bad(h, j):
                return h*j*(j*j-b*h*h)*quadratic(f1, h, j)*quadratic(f2, h, j) % prime == 0

            directions = 1 + sum(bad(1, j) for j in range(prime))
            bad_pairs = sum(bad(h, j) for h, j in product(range(prime), repeat=2))
            assert directions <= 8 and bad_pairs == 1+(prime-1)*directions
            direction_tests += 1
            coords = {((a+n*step)*D*D+E) % prime for n in range(prime)}
            assert len(coords) == prime
            squares = {z*z % prime for z in range(prime)}
            forbidden = []
            for n in range(prime):
                at = a+n*step
                assert (at+r) % p == (b*at+k) % q == 0
                s2 = (at+r)//p*q + (b*at+k)//q*p + ell
                direct = s2*s2-4*(at+R)*(b*at+K)
                u = D*D*at+E
                failed = direct % prime not in squares
                assert failed == ((u*u-J) % prime not in squares)
                forbidden.append(failed)
            nbad = sum(forbidden)
            assert not forbidden[0] and 2*nbad in (prime-1, prime+1)
            centers[prime] = [prime*indicator-nbad for indicator in forbidden]
            assert sum(centers[prime]) == 0
            local_tests += 1
        assert len(centers) >= 2
        for left, right in combinations(centers, 2):
            # Use a shifted progression to include negative signed indices.
            cov = sum(centers[left][i % left] * centers[right][i % right]
                      for i in range(-37, -37+left*right))
            assert cov == 0
            joint_tests += 1
    print(f"finite-field norm equations={equations} bad-slope tables={direction_tests} "
          f"progression residue tables={local_tests} full CRT covariance periods={joint_tests}")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    polynomial_checks()
    box_oracle_checks()
    threshold_checks()
    counts = Counter()
    examples = {}
    digest = sha256()
    # At this site the graph contains a true reflection, different products
    # with one inner sum, and one product with two different inner sums.
    edges = graph(20, 2, 0, 59)
    for first, second in product(edges, repeat=2):
        check_translation(20, 20, 2, first, second, counts, examples)
    cases = (
        (2, 0, 256, 96, Fraction(15, 4), Fraction(9, 2), 54),
        (3, 4, 512, 96, Fraction(3, 2), Fraction(7, 2), 50),
        (5, 30, 1024, 256, Fraction(1, 2), Fraction(5, 2), 72),
        (2, 0, 65536, 8192, Fraction(1, 4), Fraction(1), 12),
        (5, 30, 1048576, 32768, Fraction(1, 2), Fraction(1), 44),
        (2, 0, 2**30, 2**18, Fraction(1, 4), Fraction(1), 12),
    )
    def run_block(*args):
        digest_row(digest, *args, isolation_block(*args, counts, examples))

    for args in cases:
        run_block(*args)
    # Positive solutions of S^2-8A^2=d^2 give larger physical regression
    # examples with a=A-1 and D=A. Probe the entire three-site neighborhood.
    unit_sum, unit_parameter = 1, 0
    for n in range(1, 15):
        unit_sum, unit_parameter = 3*unit_sum+8*unit_parameter, unit_sum+3*unit_parameter
        if n in (8, 10, 14):
            for d in (501, 5003):
                A, S = d*unit_parameter, d*unit_sum
                assert S*S-8*A*A == d*d
                run_block(2, 0, A-1, 3, Fraction(13, 4), Fraction(7, 2), 42)
    for field in ("box_isolated", "isolated_extended", "before_fail", "after_fail",
                  "jump_fail", "unique_fail", "equal_sum_distinct_products",
                  "equal_product_distinct_sums", "reflections", "negative_lags",
                  "zero_lags", "positive_lags", "negative_r", "negative_k", "negative_ell"):
        assert counts[field] > 0, field
    print("totals", " ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    print(f"all isolation blocks sha256={digest.hexdigest()}")
    residue_checks(examples)


if __name__ == "__main__":
    main()
