"""Construct primitive rational directions and check physical terminal pairs by division."""
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt

from check_square_clusters import ceil_sqrt, eligible_outers


def make_centre(b, c, m, n, width, pell_unit):
    """Start with a small negative norm, then enlarge it by Pell multiplication."""
    k = m*n
    unit_s, unit_t = pell_unit
    assert unit_s**2-b*unit_t**2 == 1
    for seed_u in range(ceil_sqrt(k*width), 2*ceil_sqrt(k*width)):
        seed_v = isqrt(b*seed_u**2 + 4*k*c - k*width//8)
        norm = seed_v**2-b*seed_u**2
        if gcd(seed_u, seed_v) != 1 or not -k*width//4 <= norm-4*k*c <= -k*width//10:
            continue
        u, v = seed_u, seed_v
        while u*u < 6*k*(width**5 + 1):
            u, v = unit_s*u + unit_t*v, b*unit_t*u + unit_s*v
        assert v*v-b*u*u == norm and gcd(u, v) == 1
        return u, v
    raise AssertionError("no centre in the specified seed interval")


def slots(value, m, n, low, high):
    """Enumerate first coordinates, independently of a CRT representative."""
    result = []
    for first in range((value+low+2*n-1)//(2*n), (value+high)//(2*n)+1):
        second, remainder = divmod(value-n*first, m)
        if remainder:
            continue
        signed = n*first-m*second
        assert first > 0 and second > 0 and low <= signed <= high
        assert (signed+value) % (2*n) == (value-signed) % (2*m) == 0
        result.append((first, second))
    return result


def test_direction(b, c, m, n, width, unit):
    k = m*n
    assert gcd(m,n) == 1 and 2*m <= n and k*k <= width
    u, v = make_centre(b, c, m, n, width, unit)
    X = u*u//(6*k)
    band_start = min(isqrt(X)//2, isqrt(X*m//n))
    side = isqrt(k*width)
    uslots = slots(u, m, n, side//8, side//3)
    vslots = slots(v, m, n, side, 5*side//4)
    assert len(uslots) >= 2 and len(vslots) >= 2
    rows = []
    products = set()
    common_base = u*u//(4*k)-width//2
    signature = sha256()
    for p, M in uslots:
        for q, N in vslots:
            if gcd(p, q) != 1 or gcd(M, N) != 1:
                continue
            U, V = p*M, q*N
            P = U*V
            x, y = sorted((p*N, q*M))
            s = x+y
            D = (U+V-c)//(b+1)
            assert X <= D < 2*X and common_base <= D < U
            assert D <= x < y and D <= U < V and x*y == U*V
            assert p < M and p**4 >= X and p*p <= X
            assert band_start <= p <= 2*band_start
            assert 4*D*(b*D+c) < s*s and s <= isqrt(4*D*(b*D+c)) + width
            assert s < (b+1)*D+c <= U+V < (b+1)*(D+1)+c
            assert eligible_outers(P, (b+1)*D+c, D) == [(U,V)]
            assert eligible_outers(P, (b+1)*(D+1)+c, D+1) == []
            assert p == min(U//gcd(U,f) for f in (x,y))
            assert (P,s) not in products
            products.add((P,s))
            rows.append((D,p,M,q,N))
            signature.update(f"{D} {P} {s} {p} {q}\n".encode("ascii"))
    assert len(rows) >= 5
    endpoint = Counter(row[0] for row in rows)
    denominators = Counter(row[1] for row in rows)
    diagonal = Counter((row[0], row[1]) for row in rows)
    wanted = (len(rows)**2 - sum(t*t for t in endpoint.values()) -
              sum(t*t for t in denominators.values()) + sum(t*t for t in diagonal.values()))
    checked = 0
    for D, p, M, q, N in rows:
        for DD, pp, MM, qq, NN in rows:
            if D == DD or p == pp:
                continue
            assert abs(D-DD) <= width and X*(p-pp)**2 <= 16*p*p*width
            factor = gcd(pp-p, MM-M)
            assert (abs(pp-p)//factor, abs(MM-M)//factor) == (m,n)
            assert n*p+m*M == n*pp+m*MM == u and n*q+m*N == n*qq+m*NN == v
            checked += 1
    assert checked == wanted and checked > 0
    print(f"b={b} c={c} W={width} m={m} n={n} X={X} "
          f"slots={len(uslots)}x{len(vslots)} physical={len(rows)} "
          f"distinct_ends={len(endpoint)} pairs={checked} sha256={signature.hexdigest()}")
    return len(rows), checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    cases = ((2, 0, 1, 2, 8192, (3, 2)), (3, 4, 2, 5, 32768, (2, 1)),
             (5, 30, 3, 7, 65536, (9, 4)), (8, 7, 4, 9, 65536, (3, 1)),
             (5, 30, 1, 19, 32768, (9, 4)))
    totals = tuple(map(sum, zip(*(test_direction(*args) for args in cases))))
    print("Total physically distinct terminal witnesses and qualifying ordered pairs:", *totals)
