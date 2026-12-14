"""Integer checks for arithmetic-barriers.tex. Run Python 3 without -O."""
from hashlib import sha256
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O: the tests use assert.")


def primes_to(bound):
    sieve = bytearray([1]) * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            for n in range(p * p, bound + 1, p):
                sieve[n] = 0
    return [p for p in range(2, bound + 1) if sieve[p]]


PRIMES = primes_to(100_000)


def divisors(n):
    """Full positive divisor set in the stated finite range."""
    assert 1 <= n <= 100_000**2
    ans = [1]
    for p in PRIMES:
        if p * p > n:
            break
        if n % p:
            continue
        power = 1
        extra = []
        while n % p == 0:
            n //= p
            power *= p
            extra.extend(d * power for d in ans)
        ans.extend(extra)
    if n > 1:
        ans += [d * n for d in ans]
    return ans


def jumps(a, E, first_only=False):
    """Find all upward jumps, or stop after the largest when requested."""
    s = 2 * a + E
    found = set()
    for j in range((E * E - 1) // (4 * a), 0, -1):
        n = 2 * s + j
        factors = divisors(n)
        for u in divisors(j):
            v = j // u
            if v < u:
                continue
            for d in factors:
                e = n // d
                if (d - u) % 2 or (e - v) % 2 or u >= d or v >= e:
                    continue
                p, t = (d - u) // 2, (e - v) // 2
                if p * t < a or p * v == t * u:
                    continue
                x, y = sorted(((p + u) * t, p * (t + v)))
                z, w = p * t, (p + u) * (t + v)
                assert a <= x < y and a <= z < w
                assert x + y == s and z + w == s + j and x * y == z * w
                assert E * E - 4 * a * j == (x - y)**2 + 4 * (z - a) * (w - a)
                found.add(j)
                if first_only:
                    return found
    return found


def direct(a, width):
    """Independently enumerate all products incident to sums up to 2a+width."""
    cap = (2 * a + width)**2 // 4
    products = {}
    for x in range(a, isqrt(cap) + 1):
        for y in range(x + 1, cap // x + 1):
            products.setdefault(x * y, []).append(x + y)
    out = [set() for _ in range(width + 1)]
    for sums in products.values():
        for s in sums:
            if s <= 2 * a + width:
                out[s - 2 * a].update(t - s for t in sums if t > s)
    return out


def floor_R(a, n):
    # floor((sqrt(n)-2 sqrt(a))^2) = n+4a-ceil(sqrt(16an)).
    return n + 4 * a - isqrt(16 * a * n - 1) - 1


def check_small():
    starts = edges = inverse = 0
    for a in range(2, 65):
        width = 2 * a
        graph = direct(a, width)
        image = {}
        for E in range(1, width + 1):
            assert jumps(a, E) == graph[E]
            starts += 1
            edges += len(graph[E])
            k = E * E // (4 * a)
            n = 4 * a + 2 * E + k
            assert floor_R(a, n) == k and n not in image
            image[n] = k
        for n in range(min(image), max(image) + 1):
            k = floor_R(a, n)
            # R(n+1) < k+1 iff its floor is at most k.
            occurs = (n - k) % 2 == 0 and floor_R(a, n + 1) <= k
            assert occurs == (n in image)
            inverse += 1
        if a == 6:
            crossed = {2*a + E + t for E in range(width+1)
                       for j in graph[E] for t in range(j)}
            assert 16 not in crossed and 17 in crossed and 18 not in crossed
    print("Exact window check: a=2..64, E=1..2a")
    print("starts,upward_edges,inverse_coordinates", starts, edges, inverse)


def check_local_counts():
    tests = 0
    for h in range(2, 13):
        for p in primes_to(47):
            if p <= 2 * h:
                continue
            for i in range(1, h + 1):
                bad = {(i - j) % p for j in range(1, h + 1)}
                pairs = sum(d * e % p not in bad for d in range(p) for e in range(p))
                assert pairs == (p - 1) * (p - h)
                tests += 1
    print("Prime residue-pair counts", tests)


def Q(h):
    def one(p):
        r = p
        while r <= h:
            r *= p
        return r
    return prod(one(p) for p in primes_to(2 * h))


def check_blocks():
    # Each multiplier is a finite witness, located by scanning multiples of Q.
    # The finite sifting cap 3h is illustrative; absence of divisors is
    # verified directly, without relying on an asymptotic starting point.
    print("h,Q,multiplier,N,a,D,K,first_cut,last_cut,lower_bound")
    for h, m in [(4, 3972), (6, 101), (8, 153), (9, 3), (10, 114)]:
        N = m * Q(h)
        K = h // 4
        a = N // 4 - 7 * isqrt(N * K) // 16
        D = isqrt(a * K)
        lo, hi = N // (4 * D), isqrt(N + h)
        assert lo * 4 * D <= N and N + h < (hi + 1)**2
        for i in range(1, h + 1):
            n = N + i
            assert n % i == 0
            assert all((n // i) % p for p in primes_to(3 * h))
            assert all(n % d for d in range(lo, hi + 1))
        first, last = (N + K) // 2 + 1, (N + h - K) // 2
        assert 2 * a + D <= first <= last <= 2 * a + 2 * D < a * (a + 1)
        assert D * D <= a * K and N + K < 2 * first and 2 * last + K <= N + h
        print(h, Q(h), m, N, a, D, K, first, last, a * a * (last - a), sep=",")


def sample_losses():
    # Deterministic grid, no distributional inference. Losses share denominator 4a.
    digest = sha256()
    print("sample,a,D,count,denominator,loss_numerators_at_ranks_8_32_56")
    for exponent, power in [(18, 14), (22, 17), (26, 20), (30, 23)]:
        D = 2**power
        for sample in ["aligned", "shifted"]:
            a = 2**exponent + (37 if sample == "shifted" else 0)
            losses = []
            for r in range(64):
                if sample == "aligned":
                    E = D + (2 * r + 1) * D // 128
                else:
                    key = f"arithmetic-barriers {a} {D} {r}".encode("ascii")
                    E = D + int.from_bytes(sha256(key).digest(), "big") % (D + 1)
                J = max(jumps(a, E, first_only=True), default=0)
                loss = E * E - 4 * a * J
                assert loss > 0
                if E % isqrt(a) == 0 and isqrt(a)**2 == a:
                    k = E // isqrt(a)
                    assert J == (k * k - 1) // 4
                losses.append(loss)
                digest.update(f"{a} {E} {J} {loss}\n".encode("ascii"))
            losses.sort()
            print(sample, a, D, len(losses), 4*a, *(losses[r-1] for r in (8, 32, 56)), sep=",")
    print("SHA-256 of a E J loss_numerator lines", digest.hexdigest())


if __name__ == "__main__":
    check_small()
    check_local_counts()
    check_blocks()
    sample_losses()
