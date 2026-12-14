"""Exact finite checks for square centres, physical witnesses and strict jumps."""
from collections import Counter, defaultdict
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "linear-tail"))
from check_frontier import first_crossing


def ceil_sqrt(n):
    return isqrt(n - 1) + 1 if n > 0 else 0


def test_strip(b, c, lo, hi, error):
    """Enumerate first by T, then independently by S, including both bounds."""
    pairs = set()
    for t in range(lo, hi):
        target = b*t*t + c
        for s in range(ceil_sqrt(target-error), isqrt(target+error)+1):
            pairs.add((t, s))
    inverse = set()
    for s in range(ceil_sqrt(b*lo*lo+c-error), isqrt(b*(hi-1)**2+c+error)+1):
        tlo = ceil_sqrt((s*s-c-error+b-1)//b)
        thi = isqrt((s*s-c+error)//b)
        for t in range(max(lo, tlo), min(hi, thi+1)):
            inverse.add((t, s))
    assert pairs == inverse
    norm = [s*s-b*t*t-c for t, s in pairs]
    assert len(pairs) > 0 and all(-error <= d <= error for d in norm)
    return len(pairs)


def grid(t, s, i, j):
    outer = (t*t-i*i, s*s-j*j)
    inner = sorted(((t-i)*(s+j), (t+i)*(s-j)))
    product = outer[0]*outer[1]
    assert inner[0]*inner[1] == product
    assert sum(inner) == 2*(t*s-i*j)
    assert inner[1]-inner[0] == 2*abs(s*i-t*j)
    return (product, sum(inner)), tuple(inner), outer


def eligible_outers(product, target, floor):
    """Search every possible smaller factor while z(target-z) ≤ product."""
    assert 4*product < target*target
    z = floor
    result = []
    while 2*z < target and z*(target-z) <= product:
        larger, remainder = divmod(product, z)
        if remainder == 0 and z < larger and z+larger >= target:
            result.append((z, larger))
        z += 1
    return result


def min_den(outer, inner):
    return min(outer//gcd(outer, f) for f in inner)


def check_centre(b, c, t, s, width):
    e = s*s-b*t*t-c
    ulo = width//(5*ceil_sqrt(b))
    uhi = 2*ulo
    amin, amax = t*t-uhi, t*t-ulo
    records = {}
    multiplicities = Counter()
    terminal_classes = defaultdict(dict)
    for i in range(1, isqrt(ulo)+1):
        for j in range(1, isqrt(b*ulo+e)+1):
            key, inner, outer = grid(t, s, i, j)
            if inner[0] == inner[1]:
                continue
            u, v = outer
            assert amax <= u < v and v >= b*amax+c and amax <= inner[0]
            assert key[1] < (b+1)*amin+c
            assert key[1] <= isqrt(4*amin*(b*amin+c)) + width
            exact = eligible_outers(key[0], (b+1)*amin+c, amin)
            assert outer in exact
            assert all(pair == outer or (b*pair[0], pair[1]) == (v, b*u)
                       for pair in exact)
            observed = min(min_den(z, inner) for z, _ in exact)
            first = min((t-i)//gcd(t-i, s-j), (t+i)//gcd(t+i, s+j))
            assert first == min_den(u, inner)
            if len(exact) == 2:
                reflected = min((s-j)//gcd(s-j, b*(t-i)),
                                (s+j)//gcd(s+j, b*(t+i)))
                assert v % b == 0 and observed == min(first, reflected)
            if key not in records and max(gcd(t-i, s-j), gcd(t+i, s+j)) <= 16:
                def cutoff(pair):
                    return min(pair[0], (sum(pair)-c)//(b+1))

                terminal = max(exact, key=cutoff)
                last = cutoff(terminal)
                assert amax <= last
                assert terminal in eligible_outers(key[0], (b+1)*last+c, last)
                assert not eligible_outers(key[0], (b+1)*(last+1)+c, last+1)
                if terminal == outer:
                    divisor = gcd(t-i, s-j)
                    p, q = (t-i)//divisor, (s-j)//divisor
                else:
                    divisor = gcd(s-j, b*(t-i))
                    p, q = (s-j)//divisor, b*(t-i)//divisor
                assert gcd(p, q) == 1 and p in (terminal[0]//gcd(terminal[0], f) for f in inner)
                assert any(p*f == q*terminal[0] for f in inner)
                terminal_classes[terminal == outer, divisor][key] = (last, p)
            records[key] = observed, len(exact)
            multiplicities[key] += 1
    assert records and max(multiplicities.values()) <= 2
    values = []
    max_rounded = max_exact = 0
    transcript = sha256()
    for (product, total), (mark, outer_count) in sorted(records.items()):
        transcript.update(f"{product} {total} {mark} {outer_count}\n".encode("ascii"))
    for a in range(amin, amax+1):
        u, v = t*t-a, s*s-b*a-c
        i, j = isqrt(u), isqrt(v)
        if s*i == t*j:
            j -= 1
        key, inner, outer = grid(t, s, i, j)
        assert a <= inner[0] < inner[1] and a <= outer[0] < outer[1]
        assert key[1] < (b+1)*a+c <= sum(outer)
        base = 4*a*(b*a+c)
        assert (key[1]**2-base)//4 == ((s*i-t*j)**2 +
            (t*t-i*i)*(v-j*j) + (u-i*i)*(s*s-v))
        exact_sum, _, _ = first_crossing(a, b, c)
        assert base < exact_sum**2 and exact_sum <= key[1]
        values.append(exact_sum)
        max_exact = max(max_exact, exact_sum-isqrt(base))
        max_rounded = max(max_rounded, key[1]-isqrt(base))
        transcript.update(f"{a} {exact_sum} {key[1]}\n".encode("ascii"))
    assert all(x <= y for x, y in zip(values, values[1:]))
    jumps = sum(x < y for x, y in zip(values, values[1:]))
    # A constant run of length L must satisfy 2 sqrt(b) (L−1) < max_exact.
    longest = run = 1
    for x, y in zip(values, values[1:]):
        run = run+1 if x == y else 1
        longest = max(longest, run)
    assert 4*b*(longest-1)**2 < max_exact**2
    assert (jumps+1)*longest >= len(values)
    large = sum(16*mark >= t for mark, _ in records.values())
    reflected = sum(count == 2 for _, count in records.values())
    assert large
    close_pairs = 0
    for group in terminal_classes.values():
        endpoints = Counter(last for last, p in group.values())
        denominators = Counter(p for last, p in group.values())
        same_both = Counter(group.values())
        predicted = (len(group)**2 - sum(n*n for n in endpoints.values()) -
                     sum(n*n for n in denominators.values()) + sum(n*n for n in same_both.values()))
        direct = 0
        for last, p in group.values():
            for other_last, other_p in group.values():
                assert abs(p-other_p) <= ceil_sqrt(width)
                assert abs(last-other_last) <= width
                direct += last != other_last and p != other_p
        assert direct == predicted
        close_pairs += direct
    assert close_pairs > 0
    print(f"b={b} c={c} T={t} S={s} e={e} W={width} u=[{ulo},{uhi}] "
          f"sites={len(values)} persistent={len(records)} min_d_at_least_T_over_16={large} "
          f"two_outers_at_start={reflected} actual_jumps={jumps} longest_run={longest} "
          f"close_terminal_pairs={close_pairs} ceil_max_gap={max_exact} ceil_max_grid_gap={max_rounded} "
          f"sha256={transcript.hexdigest()}")
    return len(values), len(records), jumps, reflected, close_pairs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    blocks = ((2, 0, 1000, 5300, 8), (3, 4, 2500, 16950, 47),
              (5, 30, 6400, 64132, 128), (8, 7, 4096, 17000, 64))
    counts = [test_strip(*args) for args in blocks]
    print("Two exact strip enumerations (T-first/S-first):", counts, "total", sum(counts))
    cases = ((2, 0, 10497, 14845, 256), (3, 4, 16686, 28901, 512),
             (5, 30, 64079, 143285, 1024), (8, 7, 54251, 153445, 624))
    totals = tuple(map(sum, zip(*(check_centre(*args) for args in cases))))
    assert totals[3] > 0
    print("Total sites, persistent witnesses per centre, actual jumps, reflected cases, "
          "ordered terminal pairs at different sites and denominators:", *totals)
