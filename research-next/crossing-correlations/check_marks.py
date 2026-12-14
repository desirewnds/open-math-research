"""Check marked witnesses by direct factorization and by rational slopes."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crossing-layers"))
from check_layers import by_graph, sum_limit


def direct_marks(begin, end, b, c, width, bound):
    """Choose the smallest admissible outside factor independently for every (P,s)."""
    outside = {}
    for a, s, product, r, k in by_graph(begin, end, b, c, width):
        key = (a, product, s)
        outside[key] = min(outside.get(key, a + r), a + r)
    marks = {}
    for key, factor in outside.items():
        a, product, s = key
        gap = isqrt(s * s - 4 * product)
        x, y = (s - gap) // 2, (s + gap) // 2
        assert a <= x < y and x * y == product
        mark = min(factor // gcd(factor, x), factor // gcd(factor, y))
        if mark <= bound:
            marks[key] = mark
    return marks


def candidate_slopes(begin, b, c, width, bound):
    """Exact coarse screen from a(q-sqrt(b)p)^2 <= (c+width) p q."""
    assert c < begin
    # A smaller sum for the same product puts both inner factors strictly
    # between A and B. Also each is below H, so 1 < z < b+2 here.
    ceiling = -(-width.numerator // width.denominator)
    alpha_upper = isqrt(b) + 1
    for p in range(1, bound + 1):
        for q in range(p + 1, (b + 2) * p):
            if gcd(p, q) != 1:
                continue
            left = begin * (q * q - b * p * p) ** 2
            right = (c + ceiling) * p * q * (q + alpha_upper * p) ** 2
            if left <= right:
                yield p, q


def congruence_marks(begin, end, b, c, width, bound):
    """Use integral coordinates r and j on each slope's triangle."""
    caps = [sum_limit(a, b, c, width) for a in range(begin, end)]
    found = {}
    for p, q in candidate_slopes(begin, b, c, width, bound):
        p2, q2 = p * p, q * q
        for a, cap in enumerate(caps, begin):
            top = p * q * cap - (q2 + b * p2) * a - c * p2
            for r in range(-a % p, top // (q2 - p2) + 1, p):
                max_j = (top - (q2 - p2) * r) // p2
                for j in range((r - c - b * a) % q, max_j + 1, q):
                    k = c + j - r
                    if k % b == 0 and 0 <= k < b * r:
                        continue
                    A, B = a + r, b * a + k
                    M, L = A // p, B // q
                    x, y = q * M, p * L
                    if not (a <= A < B and a <= min(x, y) and x != y):
                        continue
                    if x + y >= (b + 1) * a + c:
                        continue
                    other_p = M // gcd(M, L)
                    if p > other_p or (p == other_p and x > y):
                        continue
                    key = (a, A * B, x + y)
                    assert key not in found and x * y == A * B and x + y <= cap
                    found[key] = p
    return found


def verify_case(b, c, begin, length, w1, w2):
    """Compare each ordered-pair count, including overlaps and unequal cutoffs."""
    end = begin + length
    fourth_root = isqrt(isqrt(begin))
    product_cap = isqrt(begin)
    min_candidate = next(candidate_slopes(begin, b, c, w1, product_cap))[0]
    bound = max(2 * fourth_root, product_cap // min_candidate)
    direct = direct_marks(begin, end, b, c, w1, bound)
    from_slopes = congruence_marks(begin, end, b, c, w1, bound)
    assert direct == from_slopes, (b, c, begin, (direct.items() ^ from_slopes.items()))

    first, second = defaultdict(set), defaultdict(set)
    all_marks, narrow_marks = defaultdict(list), defaultdict(list)
    for (a, product, s), p in direct.items():
        all_marks[a].append(p)
        if p <= fourth_root:
            first[a].add((product, s))
        if s <= sum_limit(a, b, c, w2):
            narrow_marks[a].append(p)
            if fourth_root // 2 < p <= 2 * fourth_root:
                second[a].add((product, s))
    enumerated_pairs = Counter()
    triangle_pairs = Counter()
    records = defaultdict(list)
    for (a, product, s), p in from_slopes.items():
        records[a].append((product, s, p))
    for a, row in records.items():
        for product, s, p in row:
            for other, other_s, q in row:
                if (other, other_s) == (product, s) or other_s > sum_limit(a, b, c, w2):
                    continue
                if p <= fourth_root and fourth_root // 2 < q <= 2 * fourth_root:
                    enumerated_pairs[a] += 1
                if p * q <= product_cap:
                    triangle_pairs[a] += 1

    by_parameter = {}
    for a in range(begin, end):
        n, m = len(first[a]), len(second[a])
        same = len(first[a] & second[a])
        assert n * m - same == enumerated_pairs[a]
        narrow = sorted(narrow_marks[a])
        total = sum(bisect_right(narrow, product_cap // p) for p in all_marks[a])
        diagonal = sum(q * q <= product_cap for q in narrow)
        assert total - diagonal == triangle_pairs[a]
        by_parameter[a] = (n, m, same, enumerated_pairs[a], triangle_pairs[a])
    digest = sha256()
    for (a, product, s), p in sorted(direct.items()):
        digest.update(f"{a} {product} {s} {p}\n".encode("ascii"))
    for a, row in by_parameter.items():
        digest.update((" ".join(map(str, (a, *row))) + "\n").encode("ascii"))
    pairs = sum(enumerated_pairs.values())
    triangle = sum(triangle_pairs.values())
    shared = sum(row[2] for row in by_parameter.values())
    print(f"b={b} c={c} a=[{begin},{end}) widths={w1},{w2} P={fourth_root} B={bound} "
          f"marked={len(direct)} shared={shared} rectangular={pairs} triangular={triangle} "
          f"sha256={digest.hexdigest()}")
    return len(direct), shared, pairs, triangle


def main():
    cases = (
        (2, 0, 4096, 4096, Fraction(4), Fraction(3)),
        (2, 1, 16384, 4096, Fraction(5), Fraction(7, 2)),
        (3, 4, 8192, 4096, Fraction(7, 2), Fraction(7, 2)),
        (5, 30, 4096, 4096, Fraction(6), Fraction(4)),
        (5, 30, 65536, 8192, Fraction(8), Fraction(5)),
        (8, 1, 16384, 4096, Fraction(6), Fraction(9, 2)),
        (12, 6, 16384, 4096, Fraction(7), Fraction(5)),
        (18, 0, 32768, 4096, Fraction(6), Fraction(9, 2)),
    )
    totals = [verify_case(*case) for case in cases]
    marked, shared, pairs, triangle = map(sum, zip(*totals))
    assert shared and pairs and triangle
    print(f"total parameter_instances={sum(case[3] for case in cases)} "
          f"marked={marked} shared={shared} rectangular={pairs} triangular={triangle}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer assertions must be enabled.")
    main()
