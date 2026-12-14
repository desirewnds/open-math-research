"""Independent integer certificate for the three enclosures in pell-profile.tex.

Run with python -B independent_check.py. Only the Python standard library is used.
The sieve lifts roots of d^2 = 180 modulo prime powers. Phase ordering and
comparison of the finite extrema take place exactly in Q(sqrt(20)).
"""
from array import array
from fractions import Fraction
from functools import cmp_to_key
from math import isqrt, lcm
from typing import NamedTuple


LIMIT = 10_000_000
CUTOFF = 1_024
GRID = 10**18


class Phase(NamedTuple):
    s: int
    t: int
    d: int


class QuadraticValue(NamedTuple):
    # Represents (constant + radical * sqrt(20)) / denominator.
    constant: int
    radical: int
    denominator: int


def split_primes(limit):
    """Odd-only sieve for exactly the primes congruent to 1 or 4 modulo 5."""
    odd = bytearray(b"\x01") * ((limit+1)//2)
    odd[0] = 0
    for p in range(3, isqrt(limit)+1, 2):
        if odd[p//2]:
            start = p*p//2
            odd[start::p] = bytes((len(odd)-1-start)//p + 1)
    for i, is_prime in enumerate(odd):
        p = 2*i+1
        if is_prime and p % 5 in (1, 4):
            yield p


def root_180(p):
    """Find one square root of 180 modulo a split prime p."""
    a = 180 % p
    if p % 4 == 3:
        return pow(a, (p+1)//4, p)

    # Cipolla's algorithm. In F_p[u]/(u^2-w), (b+u)^(p+1) = b^2-w = a.
    b = 0
    while True:
        w = (b*b-a) % p
        if w == 0:
            return b
        if pow(w, (p-1)//2, p) == p-1:
            break
        b += 1

    exponent = (p+1)//2
    x, y = 1, 0
    c, h = b, 1
    while exponent:
        if exponent % 2:
            x, y = (x*c+y*h*w) % p, (x*h+y*c) % p
        c, h = (c*c+h*h*w) % p, (2*c*h) % p
        exponent //= 2
    assert y == 0
    return x


def count_and_sum():
    extracted = array("Q", [1]) * (LIMIT+1)
    counts = array("I", [1]) * (LIMIT+1)
    # The 2-adic valuation of d^2-180 is 2 for 4|d, and 4 for d=2 mod 4.
    # A multiple of 3 gives valuation 2 at 3; a multiple of 5 gives 1 at 5.
    # All other prime divisors p have 5=(d/6)^2 mod p, so p=1 or 4 mod 5.
    for d in range(4, LIMIT+1, 4):
        extracted[d] = 4
    for d in range(2, LIMIT+1, 4):
        extracted[d] = 16
        counts[d] = 3
    for d in range(3, LIMIT+1, 3):
        extracted[d] *= 9
    for d in range(5, LIMIT+1, 5):
        extracted[d] *= 5

    prime_count = 0
    for p in split_primes(LIMIT):
        prime_count += 1
        root = root_180(p)
        assert 0 < root < p and (root*root-180) % p == 0
        inverse = pow(2*root, -1, p)
        modulus, exponent = p, 1
        while modulus < LIMIT*LIMIT and min(root, modulus-root) <= LIMIT:
            for residue in (root, modulus-root):
                for d in range(residue, LIMIT+1, modulus):
                    extracted[d] *= p
                    # After level k-1 the local factor is k. Lift it to k+1.
                    assert counts[d] % exponent == 0
                    counts[d] = counts[d]//exponent * (exponent+1)
            correction = ((180-root*root)//modulus) * inverse % p
            root += modulus*correction
            modulus *= p
            exponent += 1

    total = small = 0
    for d in range(1, LIMIT+1):
        remaining, residue = divmod(abs(d*d-180), extracted[d])
        assert residue == 0
        if remaining != 1:
            # Every possible prime up to LIMIT was handled above. The full
            # norm is less than LIMIT^2, so this remaining factor is prime.
            assert remaining > LIMIT and remaining % 5 in (1, 4)
            counts[d] *= 2
        term = GRID*counts[d]//(d*d)
        total += term
        if d <= CUTOFF:
            small += term
    return counts, prime_count, total, small


def quadratic_sign(a, b):
    """Return the sign of a+b*sqrt(20), using integers only."""
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if a*b > 0:
        return 1 if a > 0 else -1
    norm = a*a-20*b*b
    assert norm != 0
    return 1 if (norm > 0) == (a > 0) else -1


def balanced_representatives(d):
    """Use 1/sqrt(lambda) <= (s+t*sqrt(20))/sqrt(|n|) < sqrt(lambda)."""
    n = d*d-180
    if n > 0:
        # The interval for t is [-sqrt(n/5),sqrt(n/5)); s is positive.
        last = isqrt(n//5)
        for t in range(-last, last+1):
            if t > 0 and 5*t*t == n:
                continue
            square = n+20*t*t
            s = isqrt(square)
            if s*s == square:
                yield s, t
    else:
        # The interval for s is [-2*sqrt(|n|),2*sqrt(|n|)); t is positive.
        last = isqrt(-4*n)
        for s in range(-last, last+1):
            if s > 0 and s*s == -4*n:
                continue
            square = s*s-n
            t = isqrt(square//20)
            if 20*t*t == square:
                yield s, t


def sorted_phases(counts):
    rows = []
    for d in range(1, CUTOFF+1):
        representatives = list(balanced_representatives(d))
        assert len(representatives) == counts[d]
        for s, t in representatives:
            while quadratic_sign(s-1, t) < 0:
                s, t = 9*s+40*t, 2*s+9*t
            while quadratic_sign(s-9, t-2) >= 0:
                s, t = 9*s-40*t, 9*t-2*s
            assert s*s-20*t*t == d*d-180
            rows.append(Phase(s, t, d))

    def compare(left, right):
        return quadratic_sign(left.s-right.s, left.t-right.t)

    rows.sort(key=cmp_to_key(compare))
    assert all(compare(a, b) < 0 for a, b in zip(rows, rows[1:]))
    return rows


def compare_values(left, right):
    n, m = left.denominator, right.denominator
    return quadratic_sign(left.constant*m-right.constant*n,
                          left.radical*m-right.radical*n)


def truncated_extrema(rows):
    # Clear all d^2 denominators. The values in the loop have a common
    # additional denominator 4*common, which does not affect comparisons.
    common = lcm(*range(1, CUTOFF+1))**2
    weights = [common//(phase.d*phase.d) for phase in rows]
    S = sum(phase.s*w for phase, w in zip(rows, weights))
    T = sum(phase.t*w for phase, w in zip(rows, weights))
    # 1/(lambda-1) = (sqrt(20)-4)/8. The running sum is (p+q*sqrt(20))/8.
    p, q = 20*T-4*S, S-4*T
    low = high = None
    min_phase = max_phase = None
    for phase, weight in zip(rows, weights):
        s, t, d = phase
        n = d*d-180
        # Left value = 2*sqrt(20)*(p+q*sqrt(20))/(8*common*(s+t*sqrt(20))).
        a, b = 20*(q*s-p*t), p*s-20*q*t
        if n < 0:
            a, b, n = -a, -b, -n
        left = QuadraticValue(a, b, n)
        right = QuadraticValue(a, b+8*weight*n, n)
        if low is None or compare_values(left, low) < 0:
            low, min_phase = left, phase
        if high is None or compare_values(right, high) > 0:
            high, max_phase = right, phase
        p += 8*s*weight
        q += 8*t*weight

    def restore_common(value):
        return value._replace(denominator=4*common*value.denominator)

    return restore_common(low), restore_common(high), min_phase, max_phase


def quadratic_interval(value, root_lo, root_hi):
    a, b, n = value
    lower, upper = sorted((a+b*root_lo, a+b*root_hi))
    return lower/n, upper/n


def infinite_tail_upper():
    # Check the divisor-count constant used in sum_{d>D} r_d/d^2.
    exceptional = list(split_primes(63))
    assert exceptional == [11, 19, 29, 31, 41, 59, 61]
    product = Fraction(3**6, 11**2)
    for p in exceptional[1:]:
        product *= Fraction(64, p)
    assert product < Fraction(5, 2)**6
    # An explicit rational lower bound for LIMIT^(2/3).
    root_floor = Fraction(46_415_888_336, 1_000_000)
    assert root_floor > 0 and root_floor**3 < LIMIT**2
    return Fraction(15, 2)/root_floor


def logarithmic_factor():
    # (lambda-1)/(lambda+1) = 2/sqrt(5). The atanh series gives
    # 4*sqrt(5)/log(lambda) = 5 / sum_{k>=0} (4/5)^k/(2*k+1).
    partial, power = Fraction(0), Fraction(1)
    terms = 365
    for k in range(terms):
        partial += power/(2*k+1)
        power *= Fraction(4, 5)
    error = 5*power/(2*terms+1)
    return 5/(partial+error), 5/partial


def rounded_interval(lower, upper, digits):
    scale = 10**digits
    return lower*scale//1, -(-upper*scale//1)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    counts, prime_count, total, small = count_and_sum()
    assert (total, small) == (4401250119066136011, 4395250409172865991)
    print(f"Hensel sieve used {prime_count} split primes through {LIMIT}")
    print(f"Exact floor sums are {total} through {LIMIT} and {small} through {CUTOFF}")

    rows = sorted_phases(counts)
    low, high, min_phase, max_phase = truncated_extrema(rows)
    assert len(rows) == 4969
    assert min_phase == Phase(-3, 3, 3) and max_phase == Phase(2, 3, 2)
    print(f"Ordered {len(rows)} phases by exact comparisons")
    print(f"Truncated left minimum at {min_phase}, right maximum at {max_phase}")

    precision = 10**70
    floor = isqrt(20*precision**2)
    root_lo, root_hi = Fraction(floor, precision), Fraction(floor+1, precision)
    tail = infinite_tail_upper()
    rest_lo = Fraction(total-small, GRID)
    rest_hi = Fraction(total-small+LIMIT-CUTOFF, GRID)+tail
    # The tail weights have bounds J/(lambda-1)=5-sqrt(20) and
    # J*lambda/(lambda-1)=5+sqrt(20).
    for label, value, expected in (("Full liminf", low, (7426319, 7481514)),
                                   ("Full limsup", high, (25379105, 25434300))):
        finite_lo, finite_hi = quadratic_interval(value, root_lo, root_hi)
        bounds = rounded_interval(finite_lo+(5-root_hi)*rest_lo,
                                  finite_hi+(5+root_hi)*rest_hi, 6)
        assert bounds == expected
        print(f"{label} in [{bounds[0]}, {bounds[1]}]/10^6")

    factor_lo, factor_hi = logarithmic_factor()
    mean = rounded_interval(factor_lo*Fraction(total, GRID),
                            factor_hi*(Fraction(total+LIMIT, GRID)+tail), 8)
    assert mean == (1363432060, 1363482116)
    print(f"Logarithmic mean in [{mean[0]}, {mean[1]}]/10^8")


if __name__ == "__main__":
    main()
