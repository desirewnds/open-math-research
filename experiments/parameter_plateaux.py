"""Reproduce the two finite checks and strict density bound in parameter-plateaux.md."""

from fractions import Fraction
from math import isqrt


def predicted_first_sum(a):
    offsets = []
    for p in range(1, isqrt(a) + 1):
        if a % p == 0:
            t = a // p
            offsets.append(p + t if p != t else 3 * p)
    return 2 * a + min(offsets)


def first_sum_from_factor_pairs(a):
    # A lost witness has outer pair (a, product/a) and inner pair a < x < y.
    # Its lower endpoint is x+y.  The inner pair (a+1, 2a) gives a bound
    # independent of the predicted formula, since its product is divisible by a.
    for inner_sum in range(2 * a + 3, 3 * a + 2):
        for x in range(a + 1, (inner_sum + 1) // 2):
            y = inner_sum - x
            if x * y % a == 0:
                return inner_sum
    raise ArithmeticError(f"No lost witness found for a={a}")


def check_first_witnesses(limit):
    for a in range(2, limit + 1):
        predicted = predicted_first_sum(a)
        observed = first_sum_from_factor_pairs(a)
        if predicted != observed:
            raise ArithmeticError(f"a={a}: formula={predicted}, first witness={observed}")
    print(f"PASS first lost witness: all {limit - 1} parameters 2 <= a <= {limit}.")


def has_balanced_divisor(n):
    # By d <-> n/d it suffices to check the largest divisor at most sqrt(n).
    # The inclusive lower endpoint is n^(21/59), including exact 59th powers.
    d = isqrt(n)
    while n % d:
        d -= 1
    return d**59 >= n**21


def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors.append(p)
            n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def check_prime_classification(limit):
    single_count = triple_count = balanced_count = 0
    for n in range(2, limit + 1):
        factors = prime_factors(n)  # Increasing order, with multiplicities.
        threshold = n**38
        single = factors[-1] ** 59 > threshold
        # Among triples, the three largest factors maximize the smallest pair product.
        triple = len(factors) >= 3 and (factors[-2] * factors[-3]) ** 59 > threshold
        balanced = has_balanced_divisor(n)
        if sum((single, triple, balanced)) != 1:
            raise ArithmeticError(f"n={n}: single={single}, triple={triple}, balanced={balanced}")
        single_count += single
        triple_count += triple
        balanced_count += balanced
    print(f"PASS divisor classification: all {limit - 1} integers 2 <= n <= {limit}.")
    print(f"  Single large prime: {single_count}; three large factors: {triple_count}; "
          f"balanced divisor: {balanced_count}.")


def check_density_bound():
    """Certify C(38/59) > 44.007% without numerical quadrature."""
    theta = Fraction(38, 59)
    b = 1 - 3 * theta / 2
    x = (1 - theta) / (1 + theta)

    # log(1/theta) = 2 sum_{odd k >= 1} x^k/k; the omitted terms are positive.
    log_lower = 2 * sum(x**k / k for k in (1, 3, 5, 7))

    # In the ordered triple domain t <= u <= v, t+u > theta, put S=t+u+v.
    # Slice by S <= c = 1-h, with 0 <= h <= b. Integrating over u,v at
    # fixed t gives (t-2*theta+c)^2/4 for 2*theta-c <= t <= theta/2,
    # then (c-3*t)^2/4 for theta/2 <= t <= c/3. Their t-integrals sum
    # to (b-h)^3/9. Integrating the slices over h gives integral(1-S).
    volume = b**3 / 9
    integral_of_slack = b**4 / 36
    # AM-GM gives 1/(tuv) >= 27/S^3 >= 27*(1+3*(1-S)) on this domain.
    triple_lower = 27 * (volume + 3 * integral_of_slack)
    lower_bound = log_lower + triple_lower
    target = Fraction(44007, 100000)
    if lower_bound <= target:
        raise ArithmeticError(f"Density certificate {lower_bound} does not exceed {target}")
    print(f"PASS exact density: C(38/59) > {lower_bound} > {target} (44.007%).")


if __name__ == "__main__":
    check_first_witnesses(120)
    check_prime_classification(30_000)
    check_density_bound()
