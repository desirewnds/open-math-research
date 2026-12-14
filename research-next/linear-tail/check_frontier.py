"""Exact finite checks of one-step minima, Pell witnesses, and integer delays."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import isqrt


def check_edge(a, s, t, inner, outer):
    x, y = sorted(inner)
    u, v = sorted(outer)
    assert a <= x < y and a <= u < v
    assert x + y == s < t == u + v and x * y == u * v


def first_crossing(a, b, c):
    """For each possible source, enumerate every admissible outer product."""
    target = (b + 1) * a + c
    base = 4 * a * (target - a)
    for s in range(isqrt(base) + 1, target):
        largest_product = (s*s - 1) // 4
        u = a
        while 2*u < target and u * (target - u) <= largest_product:
            for v in range(target - u, largest_product // u + 1):
                gap2 = s*s - 4*u*v
                d = isqrt(gap2)
                if d*d != gap2 or (s-d) % 2:
                    continue
                inner = ((s-d)//2, (s+d)//2)
                if inner[0] < a:
                    continue
                check_edge(a, s, u+v, inner, (u, v))
                assert s*s - base == d*d + 4*a*(u+v-target) + 4*(u-a)*(v-a)
                assert (b*u+v)**2-b*s*s == (v-b*u)**2-b*d*d
                return s, inner, (u, v)
            u += 1
    return None


def by_source_pairs(a, b, c):
    """Independent oracle using division on every admissible inner product."""
    target = (b + 1) * a + c
    for s in range(2*a+1, target):
        for x in range(a, (s-1)//2 + 1):
            y = s-x
            prod = x*y
            for u in range(a, x):
                v, remainder = divmod(prod, u)
                if remainder == 0 and u+v >= target:
                    check_edge(a, s, u+v, (x, y), (u, v))
                    return s
    return None


def ideal(a, offset, steps):
    result = Fraction(offset)
    for _ in range(steps):
        result += result*result / (4*a)
    return result


def first_above_ideal_boundary(a, k):
    # An equality is below the requested strict threshold D>W_k.
    lo, hi = 0, 4*a+30
    while hi-lo > 1:
        middle = (lo+hi)//2
        if ideal(a, middle, k) > 4*a+30:
            hi = middle
        else:
            lo = middle
    return hi


def dyadic_step(a, offset):
    scale = isqrt(isqrt(a*a//offset))
    p = 1 << (scale.bit_length()-1)
    k = 2*((p*offset)//(4*a))+1
    s = 2*a+offset
    t = (a+p-1)//p
    t += (s * pow(k, -1, p) - t) % p
    v, remainder = divmod(s-(2*p+k)*t, p)
    assert remainder == 0
    if k*t == p*v:
        t += p
        v -= 2*p+k
    j = k*v
    inner = ((p+k)*t, p*(t+v))
    outer = (p*t, (p+k)*(t+v))
    check_edge(a, s, s+j, inner, outer)
    # Integer form of the exact loss identity in the macroscopic lemma.
    e = p*t-a
    assert p*p*(offset*offset-4*a*j) == (
        (2*a*k-p*offset)**2 + 4*a*k*(2*p+k)*e)
    return j, sorted(inner), outer


def small_oracle():
    count = absent = 0
    for b in (2, 3, 4, 5, 8, 9, 12):
        for c in (0, 1, 5, 30):
            for a in range(1, 21):
                data = first_crossing(a, b, c)
                assert (data[0] if data else None) == by_source_pairs(a, b, c)
                count += 1
                absent += data is None
    print(f"small exact comparisons={count}, with empty one-step minimum={absent}")
    square_tests = 0
    for m in (2, 3, 4, 9):
        for c in (0, 1, m, 2*m, 2*m+1, 30):
            for a in (128, 8192, 10**6):
                target = (m*m+1)*a+c
                pred = 2*m*a + max(1, (c+m-1)//m)
                assert pred == isqrt(4*a*(target-a))+1
                assert first_crossing(a, m*m, c)[0] == pred
                square_tests += 1
    print(f"square-slope exact minima checked={square_tests}")


def sampled_fronts():
    for a in (10**3, 10**5, 10**7, 10**9, 10**10):
        target = 6*a+30
        s, inner, outer = first_crossing(a, 5, 30)
        print(f"a={a} min_sum={s} inner={inner} outer={outer} "
              f"squared_excess={s*s-4*a*(target-a)}")
    for b in (2, 5, 8, 12):
        digest = sha256()
        extra = Counter()
        for a in range(400, 800):
            s = first_crossing(a, b, 30)[0]
            j = s - isqrt(4*a*(b*a+30)) - 1
            extra[j] += 1
            digest.update(f"{a} {s}\n".encode("ascii"))
        print(f"b={b} c=30 a=400..799 extra_integer_counts={dict(sorted(extra.items()))} "
              f"sha256={digest.hexdigest()}")


def pell_examples():
    # S+(a+3)*sqrt(20) grows by the norm-one unit 9+2*sqrt(20).
    for d in (1, 2, 5, 9):
        s, z = d, 3
        hits = 0
        for _ in range(14):
            s, z = 9*s+40*z, 2*s+9*z
            a = z-3
            target = 6*a+30
            base = 4*a*(target-a)
            assert s*s-base == d*d
            if s-1 <= isqrt(base) < s and (s-d)//2 >= a and s < target:
                check_edge(a, s, target, ((s-d)//2, (s+d)//2), (a, 5*a+30))
                hits += 1
        print(f"Pell d={d} certified minima={hits}, final_a={a}")
    # A nonsquare microscopic excess can still miss an ideal one-step crossing.
    s, z = 13, 4
    for _ in range(7):
        s, z = 9*s+40*z, 2*s+9*z
        a = z-3
        target = 6*a+30
        assert s*s-4*a*(target-a) == 29 < 4*a
        assert first_crossing(a, 5, 30)[0] > s
    print("nonsquare squared excess 29 misses the first integer crossing in 7 Pell examples")


def delay_examples():
    checked = 0
    for a in (10**5, 10**7, 10**9):
        target = 4*a+30
        first = first_crossing(a, 5, 30)[0]-2*a
        for k in range(1, 8):
            start = first_above_ideal_boundary(a, k)
            assert ideal(a, start-1, k) <= target < ideal(a, start, k)
            assert ideal(a, start, k-1) < target
            # Every integer step satisfies 4*a*j < E². Rounding this bound
            # after each iterate gives a stronger upper bound on the predecessor.
            predecessor_cap = start
            for _ in range(k-1):
                predecessor_cap += (predecessor_cap**2-1)//(4*a)
            assert predecessor_cap < first
            offset = start
            length = 0
            while offset < target and length < k+1:
                j, _, _ = dyadic_step(a, offset)
                offset += j
                length += 1
            assert length == k+1 and offset >= target
            print(f"certified distance: a={a} D={start} ideal={k} graph={length}")
            checked += 1
    assert checked == 21


def unit_log_interval(x, terms=30):
    """Enclose log(x) by truncating the atanh series on [1,2]."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lower = sum(2*z**(2*i+1)/(2*i+1) for i in range(terms))
    return lower, lower + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def log_interval(x):
    power = 0
    while x >= 2:
        x /= 2
        power += 1
    lo, hi = unit_log_interval(x)
    lo2, hi2 = unit_log_interval(Fraction(2))
    return lo+power*lo2, hi+power*hi2


def certify_phase_constant():
    # The two integer bounds enclose grid*h^n(1) after each inverse iteration.
    grid = 10**30
    n = 100_000
    low = high = grid
    for _ in range(n):
        low = (low + isqrt(low*low+4*low*grid))//2
        radical = high*high+4*high*grid
        upper_root = isqrt(radical-1)+1
        high = (high+upper_root+1)//2
    low, high = Fraction(low, grid), Fraction(high, grid)
    log4_lo, log4_hi = log_interval(Fraction(4))
    lo_log = log_interval(low)[0]
    hi_log = log_interval(high)[1]
    # For z>=1, 0 <= z+log z+1/(2z)-A(z) <= (z+1)/(3*z^3).
    c_lo = log4_lo + n - high - hi_log - 1/(2*high)
    c_hi = log4_hi + n - low - lo_log - 1/(2*low) + (low+1)/(3*low**3)
    out_grid = 10**12
    floor_lo = c_lo*out_grid // 1
    ceil_hi = -(-c_hi*out_grid // 1)
    assert 0 < floor_lo < ceil_hi and ceil_hi-floor_lo < 40
    print(f"phase constant C: [{floor_lo}, {ceil_hi}]/10^12, inverse iterates={n}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The certificate replay requires Python assertions.")
    small_oracle()
    sampled_fronts()
    pell_examples()
    delay_examples()
    certify_phase_constant()
