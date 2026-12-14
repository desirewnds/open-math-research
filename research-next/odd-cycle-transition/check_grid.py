"""Construct finite grid orbits and certify both ends of their cutoff intervals."""

from fractions import Fraction
from hashlib import sha256
from math import isqrt


RECTANGLE_Q = 1 << 21
DEN = 64
WIDTH = Fraction(1, 10**5)
# Each entry is (allowed half-length, odd prime, exponent), with n = prime**exponent.
CASES = (
    (2, 101, 54), (3, 101, 60), (4, 101, 8), (5, 101, 4),
    (6, 101, 3), (7, 101, 3), (8, 101, 2), (9, 101, 2),
    (10, 401, 1), (11, 257, 1), (12, 193, 1), (13, 157, 1),
    (14, 137, 1), (15, 113, 1), (16, 107, 1), (17, 101, 1),
)


def ceil_div(value, divisor):
    return -(-value // divisor)


def orbit_upper(z, k):
    """Round upward at every step. The guard precision is independent of z."""
    unit = 1 << 160
    current = ceil_div(z.numerator * unit, z.denominator)
    for _ in range(k):
        current = unit + ceil_div(current * current, 4 * unit)
    return Fraction(current, unit)


def make_parameter(z, k):
    # These test parameters are selected from the real model before constructing the orbit.
    target = z - WIDTH / 2
    ratio = orbit_upper(target, k) / (target - 1)
    return ratio.numerator // ratio.denominator + 1


def first_split(s, prime, exponent, B, D):
    assert prime > 2 and all(prime % p for p in range(2, isqrt(prime) + 1))
    n = prime ** exponent
    top = (s - 1) // (2 * B)
    for numerator in range(top if top % 2 else top - 1, 0, -2):
        left = numerator * B
        right = s - left
        product = left * right
        assert product % D == 0
        next_sum = D + product // D
        discriminant = next_sum ** 2 + 4 * D**2
        root = next((u for u in range(1, prime) if (u*u - discriminant) % prime == 0), None)
        if root is None:
            continue
        modulus = prime
        while modulus < n:
            multiple = (discriminant - root*root) // modulus
            root += modulus * ((multiple * pow(2 * root, -1, prime)) % prime)
            modulus *= prime
        assert (root * root - discriminant) % n == 0
        assert D < left < right and next_sum % 2
        return next_sum, root, (left, right, D, product // D)
    raise ValueError("No admissible first split")


def rectangle(s, n, D):
    p = RECTANGLE_Q + n
    stride = 2 * n
    p += stride * max(0, (RECTANGLE_Q * s - 2 * D * p) // (2 * D * stride) + 1)
    assert p % 2 and (p - RECTANGLE_Q) % n == 0 and 2 * D * p > RECTANGLE_Q * s
    t = D // RECTANGLE_Q + (s * pow(p, -1, RECTANGLE_Q) - D // RECTANGLE_Q) % RECTANGLE_Q
    if (s - p*t) // RECTANGLE_Q % 2 == 0:
        t += RECTANGLE_Q
    v = (s - p*t) // RECTANGLE_Q
    next_sum = RECTANGLE_Q*t + p*v
    assert v > t and next_sum % 2 and (next_sum-s) % n == 0
    return next_sum, (RECTANGLE_Q*v, p*t, RECTANGLE_Q*t, p*v)


def closing_pair(s, root, a, n, D):
    # s = D*w and root^2 = s^2+4D^2 (mod n). We solve for x = D*j.
    dyadic = D // DEN
    residue = -pow(s, -1, dyadic) % dyadic
    odd_part = (s + root) * pow(2 * D * D, -1, n) % n
    residue += dyadic * ((odd_part - residue) * pow(dyadic, -1, n) % n)
    stride = dyadic * n
    assert (1 + s*residue - (D*residue)**2) % stride == 0
    # Multiplying the discriminant of x(w-x) = a*n/DEN - 1 by D^2 clears denominators.
    gap_square = s*s - 4 * (D * D // DEN) * (a*n - DEN)
    assert gap_square > 0
    grid_start = ceil_div(s - isqrt(gap_square), 2 * D * D)
    j = residue + stride * ceil_div(grid_start - residue, stride)
    left = D * D * j
    right = s - left
    assert D < left < right
    last = D + left * right // D
    scale, remainder = divmod(last, D * n // DEN)
    assert remainder == 0 and scale >= a and scale % D == 0
    return scale, (left, right, D, last - D)


def construct(k, prime, exponent):
    n = prime ** exponent
    z = 1 + Fraction(n, DEN)
    a = make_parameter(z, k)
    # The first interior rectangle needs a finer grid when the starting sum grows.
    B = 1 << (34 if k == 2 else 34 + (n.bit_length() + 1) // 2)
    D = B * B
    start = D + D * n // DEN
    s, root, first = first_split(start, prime, exponent, B, D)
    rows = [first]
    for _ in range(k - 2):
        s, row = rectangle(s, n, D)
        rows.append(row)
    scale, last = closing_pair(s, root, a, n, D)
    rows.append(last)
    vertices = [scale * start // D]
    for left, right, outer, other in rows:
        x, y, u, v = [value * (scale // D) for value in (left, right, outer, other)]
        assert a <= x < y and a <= u < v
        assert x + y == vertices[-1] and x*y == u*v
        vertices.extend((x*y, u+v))
    assert vertices[-1] == scale * (vertices[0] - scale)
    return a, z, vertices


def check_endpoints(a, z, k, vertices):
    """Independent inversion on the original graph and the real lower obstruction."""
    high = max(vertices)
    assert len(vertices) == 2*k+1 and len(set(vertices)) == len(vertices)
    assert min(vertices) >= 1
    for u, v in zip(vertices, vertices[1:] + vertices[:1]):
        s, product = sorted((u, v))
        delta = s*s - 4*product
        assert delta > 0
        gap = isqrt(delta)
        assert gap*gap == delta and (s-gap) % 2 == 0 and (s-gap)//2 >= a

    # These finite inequalities suffice for the low-to-high arc proof, with no "large a".
    bound = z - WIDTH
    assert 2 < bound < a+1
    assert orbit_upper(bound, k) < a * (bound-1)
    assert orbit_upper(bound, k-1) < a+1
    low = (bound-1) * a**3 - a**2
    assert 0 < high - low < 2 * WIDTH * a**3
    # Exclude all shorter odd cycles at the exhibited cutoff as well.
    start_limit = 1 + Fraction(high, a**3) + Fraction(1, a)
    assert start_limit < a+1 and orbit_upper(start_limit, k-1) < a+1
    return low, high


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to check the certificate.")
    digest = sha256()
    print("k,parameter_bits,vertices,cutoff_bits")
    for k, prime, exponent in CASES:
        a, z, vertices = construct(k, prime, exponent)
        low, high = check_endpoints(a, z, k, vertices)
        print(k, a.bit_length(), len(vertices), high.bit_length(), sep=",")
        for value in (k, a, low.numerator, low.denominator, high, *vertices):
            digest.update(f"{value:x}\n".encode("ascii"))
    print("Each interval for C_k(a)/a^3 has width < 1/50000. Shorter cycles excluded.")
    print("SHA-256 of the exact integers in order:", digest.hexdigest())


if __name__ == "__main__":
    main()
