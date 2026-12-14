"""Replay the finite certificates by discriminants and counts of multiples."""
from hashlib import sha256
from math import isqrt

if not __debug__:
    raise RuntimeError("Use Python without -O.")


def best(a, E):
    # Fix the smaller outer factor a+r. The inner factors are the
    # roots of a quadratic with sum s and the prescribed product.
    s = 2 * a + E
    for j in range((E * E - 1) // (4 * a), 0, -1):
        r = 0
        while 2 * r < E + j:
            z, w = a + r, a + E + j - r
            disc = s*s - 4*z*w
            if disc <= 0:
                break  # z*w is increasing on this range
            delta = isqrt(disc)
            if delta*delta == disc and (s - delta) % 2 == 0:
                x, y = (s - delta) // 2, (s + delta) // 2
                if x >= a:
                    assert a <= x < y and a <= z < w and x*y == z*w
                    assert z+w == s+j and x+y == s
                    return j
            r += 1
    return 0


def check_blocks():
    # The test here needs no sifting conditions or factorization.
    cases = [
        (4, 10009440, 2500977, 1581, 5004721, 5004721),
        (6, 13998600, 3498014, 1870, 6999301, 6999302),
        (8, 3859455600, 964825463, 43927, 1929727802, 1929727803),
        (9, 3859455600, 964825463, 43927, 1929727802, 1929727803),
        (10, 2786526943200, 696630702981, 1180364, 1393263471602, 1393263471604),
    ]
    for h, N, a, D, first, last in cases:
        lo, hi = N // (4 * D), isqrt(N + h)
        assert lo > 0 and lo * (4 * D) <= N and (hi + 1)**2 > N + h
        assert sum((N + h) // d - N // d for d in range(lo, hi + 1)) == 0
        for L in range(first, last + 1):
            assert 2*a + D <= L <= 2*a + 2*D and L < a * (a+1)
            top = (L - 2*a)**2 // (4*a)
            assert N < 2 * L - top and 2 * L + top <= N + h
        if h == 10:
            assert (lo, hi, last - 2*a) == (590183, 1669289, 2065642)
    print("Blocks verified by counting multiples:", len(cases))


def check_steps():
    count = 0
    for r in range(2, 18):
        for k in range(3, 61):
            assert best(r*r, r*k) == (k*k-1)//4
            count += 1
    print("Square cases verified by discriminants:", count)
    digest = sha256()
    for a0, D in [(262144, 16384), (4194304, 131072),
                  (67108864, 1048576), (1073741824, 8388608)]:
        for a in (a0, a0 + 37):
            for i in range(64):
                if a == a0:
                    E = D + D // 128 + i * (D // 64)
                else:
                    key = f"arithmetic-barriers {a} {D} {i}".encode("ascii")
                    E = D + int(sha256(key).hexdigest(), 16) % (D + 1)
                j = best(a, E)
                digest.update(f"{a} {E} {j} {E**2-4*a*j}\n".encode("ascii"))
    assert digest.hexdigest() == "8317287bf629190674d3d054bc50a7bdbe132421141cff1a2de5a1dae4ebc7d1"
    print("512 discriminant checks, SHA-256", digest.hexdigest())


if __name__ == "__main__":
    check_blocks()
    check_steps()
