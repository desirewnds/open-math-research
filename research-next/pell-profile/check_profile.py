"""Integer checks for Pell orbits and certified bounds for the inverse-gap profile."""
from array import array
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import check_edge, log_interval

GRID = 10**18
SIEVE_LIMIT = 10_000_000
PROFILE_LIMIT = 1_024


def ceil_div(a, b):
    return -(-a // b)


def radical_floor(u, v, radicand, scale=1):
    """Exact floor of scale*(u + v*sqrt(radicand))."""
    rad = radicand * (scale*v)**2
    return scale*u + (isqrt(rad) if v >= 0 else -isqrt(rad-1)-1)


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p + 1)
    return (p for p in range(2, limit+1) if flags[p])


def sqrt_five_mod_prime(p):
    """Tonelli-Shanks on an odd split prime p != 5."""
    assert p % 5 in (1, 4)
    if p % 4 == 3:
        root = pow(5, (p+1)//4, p)
    else:
        odd, order = p-1, 0
        while odd % 2 == 0:
            odd //= 2
            order += 1
        nonresidue = 2
        while pow(nonresidue, (p-1)//2, p) == 1:
            nonresidue += 1
        c = pow(nonresidue, odd, p)
        t = pow(5, odd, p)
        root = pow(5, (odd+1)//2, p)
        while t != 1:
            v, k = t, 0
            while v != 1:
                v = v*v % p
                k += 1
                assert k < order
            mul = pow(c, 1 << (order-k-1), p)
            root = root*mul % p
            c = mul*mul % p
            t = t*c % p
            order = k
    assert root*root % p == 5 % p
    return root


def original_multiplicities(limit):
    """Sieve |d^2-180| along every possible root progression."""
    assert limit >= 14
    remaining = array("Q", (abs(d*d-180) for d in range(limit+1)))
    counts = array("I", [1]) * (limit+1)
    for p in (2, 3, 5):
        for d in range(p, limit+1, p):
            while remaining[d] % p == 0:
                remaining[d] //= p
    for p in primes_through(limit):
        if p % 5 not in (1, 4):
            continue
        root = 6*sqrt_five_mod_prime(p) % p
        for start in (root, p-root):
            for d in range(start, limit+1, p):
                val, e = remaining[d], 0
                while val % p == 0:
                    val //= p
                    e += 1
                assert e > 0
                counts[d] *= e+1
                remaining[d] = val
    # Every remaining prime exceeds limit and |d^2-180| < limit^2.
    for d in range(1, limit+1):
        if remaining[d] > 1:
            assert remaining[d] > limit and remaining[d] % 5 in (1, 4)
            counts[d] *= 2
        if d % 4 == 2:
            counts[d] *= 3
    return counts


def strip(d):
    """Enumerate sqrt(|n|) <= s+t*sqrt(20) < (9+2*sqrt(20))*sqrt(|n|)."""
    n = d*d-180
    first = 0 if n > 0 else 1
    last = isqrt(4*n-1) if n > 0 else isqrt((81*(-n)-1)//20)
    for t in range(first, last+1):
        rad = n+20*t*t
        if rad >= 0:
            s = isqrt(rad)
            if s*s == rad:
                yield s, t


def fundamental_window(s, t):
    while radical_floor(s-9, t-2, 20) >= 0:
        s, t = 9*s-40*t, 9*t-2*s
    assert radical_floor(s-1, t, 20) >= 0
    lo = radical_floor(s, t, 20, GRID)
    return lo, lo + (t != 0)


def check_endpoints():
    tested = bare_failures = 0
    first = []
    for d in range(1, 41):
        for s, t in strip(d):
            first_hit = None
            for j in range(9):
                a = t-3
                base = 4*a*(5*a+30)
                if (a > 0 and s < 6*a+30 and (s-d)//2 >= a
                        and s*s-base == d*d and (s-1)**2 <= base):
                    assert (s-d) % 2 == 0
                    check_edge(a, s, 6*a+30, ((s-d)//2, (s+d)//2), (a, 5*a+30))
                    if first_hit is None:
                        first_hit = a
                    if j >= 4:
                        for N in (a-1, a, a+1):
                            # z = 10*t + s*sqrt(5), compared without floats.
                            assert (radical_floor(20*N+70-10*t, -s, 5) >= 0) == (a <= N)
                            bare = radical_floor(20*N+60-10*t, -s, 5) >= 0
                            bare_failures += bare != (a <= N)
                            tested += 1
                s, t = 9*s+40*t, 2*s+9*t
            assert first_hit is not None
            if d == 1:
                first.append(first_hit)
    assert sorted(first) == [22, 26] and bare_failures > 0
    print(f"first d=1 parameters={sorted(first)}, neighbouring-index checks={tested}, "
          f"errors for the unshifted cutoff={bare_failures}")


def check_homogeneous(limit):
    for d in range(1, limit+1):
        n, p, count = d, 2, 1
        while p*p <= n:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            if p % 8 in (1, 7):
                count *= 2*e+1
            p += 1
        if n > 1 and n % 8 in (1, 7):
            count *= 3
        assert count == sum(isqrt(d*d+8*a*a)**2 == d*d+8*a*a for a in range(d))
    print(f"b=2,c=0 ideal counts checked by squares, d=1..{limit}")


def cube_root_floor(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    assert hi**3 >= n
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 == n else lo


def print_interval(name, lo, hi, digits=6):
    scale = 10**digits
    lower, upper = lo*scale // 1, -(-hi*scale // 1)
    assert 0 < lower <= upper
    print(f"{name} in [{lower}, {upper}]/10^{digits}")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_endpoints()
    check_homogeneous(1_000)
    counts = original_multiplicities(SIEVE_LIMIT)
    rows = []
    for d in range(1, PROFILE_LIMIT+1):
        reps = list(strip(d))
        assert len(reps) == counts[d]
        rows.extend((*fundamental_window(s, t), d) for s, t in reps)
    rows.sort()
    assert all(left[1] < right[0] for left, right in zip(rows, rows[1:]))
    print(f"b=5,c=30 ideal counts checked by strip enumeration, d=1..{PROFILE_LIMIT}, "
          f"distinct ordered representatives={len(rows)}")
    mass = sum(GRID*counts[d]//(d*d) for d in range(1, SIEVE_LIMIT+1))
    small = sum(GRID*counts[d]//(d*d) for d in range(1, PROFILE_LIMIT+1))
    print(f"sum of floor(10^18*r[d]/d^2), d=1..{SIEVE_LIMIT}: {mass}")

    # Check the explicit constant in I(m) <= (5/2)*m^(1/6).
    exempt = [p for p in primes_through(63) if p % 5 in (1, 4)]
    assert exempt == [11, 19, 29, 31, 41, 59, 61]
    product = Fraction(3**6, 11**2)
    for p in exempt[1:]:
        product *= Fraction(64, p)
    assert product < Fraction(5, 2)**6
    root_lower = cube_root_floor(SIEVE_LIMIT**2 * GRID**3)
    infinite_tail = Fraction(15*GRID, 2*root_lower)
    mass_lo = Fraction(mass, GRID)
    mass_hi = Fraction(mass+SIEVE_LIMIT, GRID) + infinite_tail
    rad = isqrt(20*GRID*GRID)
    Jlo, Jhi = Fraction(2*rad, GRID), Fraction(2*(rad+1), GRID)
    lam_lo, lam_hi = 9+Jlo, 9+Jhi
    log_lo = log_interval(lam_lo)[0]
    log_hi = log_interval(lam_hi)[1]
    print_interval("mean under harmonic sampling", Jlo*mass_lo/log_hi, Jhi*mass_hi/log_lo, 8)

    # Bound each left and right value of the truncated profile at its jumps.
    term_lo = [lo//(d*d) for lo, hi, d in rows]
    term_hi = [ceil_div(hi, d*d) for lo, hi, d in rows]
    base_lo = sum(term_lo)/(lam_hi-1)
    base_hi = sum(term_hi)/(lam_lo-1)
    prefix_lo = prefix_hi = 0
    inf_lower = inf_upper = sup_lower = sup_upper = None
    for (lo, hi, d), weight_lo, weight_hi in zip(rows, term_lo, term_hi):
        left_lo = Jlo*(base_lo+prefix_lo)/hi
        left_hi = Jhi*(base_hi+prefix_hi)/lo
        right_lo, right_hi = left_lo + Jlo/(d*d), left_hi + Jhi/(d*d)
        inf_lower = left_lo if inf_lower is None else min(inf_lower, left_lo)
        inf_upper = left_hi if inf_upper is None else min(inf_upper, left_hi)
        sup_lower = right_lo if sup_lower is None else max(sup_lower, right_lo)
        sup_upper = right_hi if sup_upper is None else max(sup_upper, right_hi)
        prefix_lo += weight_lo
        prefix_hi += weight_hi
    rest_lo = Fraction(mass-small, GRID)
    rest_hi = Fraction(mass-small + SIEVE_LIMIT-PROFILE_LIMIT, GRID) + infinite_tail
    floor_tail = Jlo*rest_lo/(lam_hi-1)
    ceiling_tail = Jhi*lam_lo*rest_hi/(lam_lo-1)
    print_interval("liminf of full A_N", inf_lower+floor_tail, inf_upper+ceiling_tail)
    print_interval("limsup of full A_N", sup_lower+floor_tail, sup_upper+ceiling_tail)


if __name__ == "__main__":
    main()
