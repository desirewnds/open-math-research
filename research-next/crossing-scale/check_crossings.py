"""Integer checks for the one-step crossing distribution manuscript."""
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path


def divisors(n):
    for k in range(1, isqrt(n) + 1):
        if n % k == 0:
            yield k
            if k * k != n:
                yield n // k


def by_short_denominator(a, b, c, w):
    """Least crossing of gap at most integer w, via p | u, p*p <= u."""
    target = (b + 1) * a + c
    cap_sum = min(target - 1, isqrt(4 * a * (b * a + c)) + w)
    cap_product = (cap_sum * cap_sum - 1) // 4
    best = None
    for u in range(a, isqrt(cap_product) + 1):
        if u * (target - u) > cap_product:
            break
        for v in range(target - u, cap_product // u + 1):
            small = [p for p in divisors(u) if p * p <= u]
            for q in divisors(v):
                for p in small:
                    if gcd(p, q) != 1:
                        continue
                    x, y = sorted((q * (u // p), p * (v // q)))
                    s = x + y
                    if a <= x < y and s <= cap_sum:
                        assert u < v and x * y == u * v and s < target <= u + v
                        best = s if best is None else min(best, s)
    return best


def original_checker():
    baseline = Path(__file__).resolve().parents[1] / "linear-tail" / "check_frontier.py"
    return run_path(str(baseline))["first_crossing"]


def check_minima(oracle):
    total = empty = 0
    for b in (2, 3, 5, 8, 12):
        for c in (0, 5, 30):
            for a in range(1, 65):
                result = oracle(a, b, c)
                for w in (1, 2, 4, 8):
                    target_sum = isqrt(4 * a * (b * a + c)) + w
                    expected = result[0] if result and result[0] <= target_sum else None
                    assert by_short_denominator(a, b, c, w) == expected, (a, b, c, w)
                    total += 1
                    empty += expected is None
    print(f"Small-denominator and discriminant minima: {total} matches, {empty} empty windows.")


def count_blocks(oracle):
    grid = 10**6
    for X in (1024, 8192, 32768):
        ceilings = []
        reciprocal_lo = reciprocal_hi = 0
        for a in range(X, 2 * X):
            s, _, _ = oracle(a, 5, 30)
            base = 4 * a * (5 * a + 30)
            excess = s*s - base
            ceilings.append(s - isqrt(base))
            # 1/gap=(s+sqrt(base))/excess. Outward round each term on the grid.
            scaled_root = isqrt(base * grid * grid)
            reciprocal_lo += (s * grid + scaled_root) // excess
            reciprocal_hi += (s * grid + scaled_root + 1 + excess - 1) // excess
        counts = [sum(d <= w for d in ceilings) for w in (1, 2, 4, 8)]
        median = sorted(ceilings)[(X-1)//2]
        print(f"Exact block b=5 c=30 X={X}: counts W=1,2,4,8 are {counts}, "
              f"lower median ceil(gap)={median}, mean reciprocal in "
              f"[{reciprocal_lo//X},{-(-reciprocal_hi//X)}]/{grid}.")


def combine(a, m, b, n):
    """Least nonnegative joint residue, or None for incompatible classes."""
    g = gcd(m, n)
    if (b - a) % g:
        return None
    reduced = n // g
    step = ((b - a) // g) * pow(m // g, -1, reduced) % reduced
    return (a + m * step) % (m * reduced)


def event_classes(p, q, b, c, width):
    assert gcd(p, q) == gcd(q, b) == 1 and width <= min(p, q)
    residues = set()
    for r in range(width):
        for e in range(width):
            residue = combine(-r, p, -(c + e) * pow(b, -1, q), q)
            assert residue is not None
            residues.add(residue)
    assert len(residues) == width * width
    return residues


def hits(a, p, q, b, c, width):
    return (-a) % p < width and (-b * a - c) % q < width


def check_intersections():
    tests = shared = 0
    for b in (2, 5, 8, 12):
        c = 30
        slopes = []
        for p in range(3, 28):
            q = isqrt(b * p * p) + 1
            if gcd(p, q) == gcd(q, b) == 1:
                slopes.append((p, q))
        # Cover nontrivial common moduli as well as coprime ones.
        for (p, q), (u, v) in list(combinations(slopes[:6], 2)):
            m, n = p * q, u * v
            g = gcd(m, n)
            det, norm = q * u - p * v, q * v - b * p * u
            assert det != 0 and norm > 0
            assert det * norm == n * (q*q + b*p*p) - m * (v*v + b*u*u)
            assert (det * norm) % g == 0
            width = min(5, p, u)
            A = event_classes(p, q, b, c, width)
            B = event_classes(u, v, b, c, width)
            joint = set()
            g1, g2 = gcd(g, u), gcd(g, v)
            assert g1 * g2 == g
            for a0 in A:
                by_windows = sum((-a0 - r) % g1 == 0 for r in range(width))
                by_windows *= sum((-b*a0 - c - e) % g2 == 0 for e in range(width))
                compatible = [b0 for b0 in B if (b0 - a0) % g == 0]
                assert len(compatible) == by_windows
                joint.update(combine(a0, m, b0, n) for b0 in compatible)
            period = lcm(m, n)
            # Reference loop reads the two original modular windows for each a.
            direct = {a for a in range(period)
                      if hits(a, p, q, b, c, width) and hits(a, u, v, b, c, width)}
            assert joint == direct
            start, length = period // 3, 2 * period + period // 5
            by_classes = sum((start + length - 1 - z) // period -
                             (start - 1 - z) // period for z in joint)
            direct_count = 2 * len(direct) + sum(
                hits(a, p, q, b, c, width) and hits(a, u, v, b, c, width)
                for a in range(start, start + length % period))
            assert by_classes == direct_count
            tests += 1
            shared += g > 1
    print(f"Two modular windows: {tests} joint periods and shifted intervals, {shared} shared moduli.")


def in_strip(b, p, q, Q):
    # 1/(64(b+1)Q^2) < q/p - sqrt(b) < 2/(64(b+1)Q^2).
    k = 64 * (b + 1) * Q * Q
    lower, upper = k * q - p, k * q - 2 * p
    square = b * (k * p)**2
    return lower > 0 and lower*lower > square and (upper <= 0 or upper*upper < square)


def check_shells():
    # X = W Q^4 fixes the real strip scale exactly. Only certified hits are sampled.
    for b, c, Q, w in ((2, 0, 512, 512), (5, 30, 1024, 1024), (12, 5, 1024, 1024)):
        X = w * Q**4
        width = w // (64 * (b + 1))
        counts, witnesses = [], []
        for T in (64, 128, 256):
            P = T * Q
            slopes = []
            for p in range(P + 1, 2 * P + 1):
                lower = isqrt(b * p*p)
                # In these specified blocks the strip reaches at most lower + 2.
                assert 2 * p < 64 * (b + 1) * Q * Q
                for q in (lower + 1, lower + 2):
                    if in_strip(b, p, q, Q) and gcd(p, q) == gcd(b, q) == 1:
                        slopes.append((p, q))
            assert slopes and width >= 1
            counts.append(len(slopes))
            for p, q in (slopes[0], slopes[len(slopes)//2], slopes[-1]):
                m = p * q
                for r, e in ((0, 0), (width - 1, 0), (0, width - 1)):
                    residue = combine(-r, p, -(c + e) * pow(b, -1, q), q)
                    a = X + (residue - X) % m
                    u, v = a + r, b * a + c + e
                    x, y = sorted(((u // p) * q, (v // q) * p))
                    s = x + y
                    assert X <= a < 2*X and a <= x < y and a <= u < v
                    assert u % p == v % q == 0 and x*y == u*v
                    assert s < (b + 1)*a + c <= u+v
                    assert (s - w)**2 <= 4*a*(b*a+c) < s*s
                    witnesses.append((a, x, y, u, v))
        digest = sha256(repr(sorted(set(witnesses))).encode("ascii")).hexdigest()
        print(f"b={b} c={c} X={X} W={w} shell counts={counts}, "
              f"{len(set(witnesses))} distinct witnesses, sha256={digest}")


def crossed_slopes():
    # Without sign and numerator restrictions, reciprocal slopes can share a whole period.
    q, p = 1, 0
    for _ in range(12):
        q, p = 3*q + 4*p, 2*q + 3*p
        assert q*q - 2*p*p == 1 and gcd(q, 2*p) == 1
        assert q*(2*p) - 2*p*q == 0
        assert gcd(p*q, q*(2*p)) == p*q
    print(f"Opposite-side Pell example: 12 reciprocal pairs, final common modulus {p*q}.")


def microscopic_blocks():
    # For b=5,c=30 the Pell unit 9+2*sqrt(20) makes a_j(d)=3(P-1)+N*d.
    # Vary d to land inside each prescribed dyadic block.
    P, N = 9, 2
    largest_d = upper = 0
    for k in range(18, 101):
        X = 2**k
        while True:
            P1, N1 = 9*P + 40*N, 2*P + 9*N
            if 3*(P1-1) + N1 > X:
                break
            P, N = P1, N1
        d = max(1, -(-(X - 3*(P-1)) // N))
        a, s = 3*(P-1) + N*d, d*P + 60*N
        root2 = 4*a*(5*a+30)
        x, y = (s-d)//2, (s+d)//2
        assert X <= a < 2*X and s*s-root2 == d*d
        assert isqrt(root2)+1 == s < 6*a+30
        assert a <= x < y and x+y == s and x*y == a*(5*a+30)
        largest_d = max(largest_d, d)
        # gap=d^2/(s+R) < d^2/s.
        upper = max(upper, -(-(X*d*d)//s))
    print(f"Microscopic minima in all 83 dyadic blocks 2^18 through 2^100: "
          f"maximum d={largest_d}, X*gap < {upper}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard Python with assertions enabled.")
    checker = original_checker()
    check_minima(checker)
    count_blocks(checker)
    check_intersections()
    check_shells()
    crossed_slopes()
    microscopic_blocks()
