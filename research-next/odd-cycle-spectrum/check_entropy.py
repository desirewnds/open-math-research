"""Check the finite graph and prime descriptions used in avoiding-colourings.md."""

import argparse
from bisect import bisect_right
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "experiments"))
from sum_product import (  # noqa: E402
    Components, SMALL_CUTOFFS, decide, first_sum_in_tail_component, sum_product_edges,
)


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = bytes((limit - start) // p + 1)
    return [p for p, marked in enumerate(sieve) if marked]


def prime_descriptions(a, cutoff):
    primes = primes_through(cutoff)
    seen = bytearray(cutoff + 1)
    singles = triples = 0
    for k in range(1, a):
        single_count = bisect_right(primes, cutoff // k)
        singles += single_count
        for p in primes[:single_count]:
            n = k * p
            assert n <= a * a or not seen[n], (a, n, "large single duplicate")
            seen[n] = 1
        triple_primes = primes[:bisect_right(primes, (a - 1) // k)]
        triple_count = 0
        for p, q, r in combinations_with_replacement(triple_primes, 3):
            n = k * p * q * r
            assert n <= cutoff and n <= (a - 1) ** 3 // (k * k)
            assert n <= a * a or not seen[n], (a, n, "large triple duplicate")
            seen[n] = 1
            triple_count += 1
        assert triple_count == comb(len(triple_primes) + 2, 3)
        triples += triple_count
    return seen, singles, triples


def check_small_products(a, offset, limit, multiplicities):
    pair_count = sum(multiplicities.values())
    lost_width = (offset * offset + 4 * a - 1) // (4 * a)
    assert max(0, offset - lost_width) ** 2 // 4 <= pair_count <= offset**2 // 4
    collisions = sum(comb(count, 2) for count in multiplicities.values())
    reconstructed = 0
    upper_bound = 0
    for p in range(1, offset + 1):
        q_count = p * offset // a
        upper_bound += q_count * comb(offset // p + 1, 2)
        for q in range(p + 1, p + q_count + 1):
            if gcd(p, q) != 1:
                continue
            first = (a + p - 1) // p
            last = (a + offset) // q
            for t, h in combinations(range(first, last + 1), 2):
                if q * t < p * h and p * q * t * h <= limit:
                    reconstructed += 1
    assert collisions == reconstructed <= upper_bound
    return collisions


def check(a):
    if a <= len(SMALL_CUTOFFS):
        cutoff = SMALL_CUTOFFS[a - 1] - 1
    else:
        m = first_sum_in_tail_component(a)
        cutoff = a * a * (m - a - 1) - 1
    assert cutoff >= a**3
    high, upper = 6 * a + 30, cutoff // (a + 2)
    components = Components(cutoff + 1)
    as_sum = bytearray(cutoff + 1)
    as_product = bytearray(cutoff + 1)
    tail_products = bytearray(cutoff + 1)
    last_sum = a + cutoff // a
    small_products = Counter()
    for s, n in sum_product_edges(a, cutoff):
        components.join(s, n)
        as_sum[s] = as_product[n] = 1
        if n <= last_sum:
            small_products[n] += 1
        if high <= s <= upper:
            tail_products[n] = 1

    colour, cycle = decide(a, cutoff)
    assert cycle is None and colour is not None
    descriptions, singles, triples = prime_descriptions(a, cutoff)
    tested = equal_only = isolated = 0
    large_cutoff = isqrt(a**5)
    for n in range(1, cutoff + 1):
        assert not (descriptions[n] and as_product[n]), (a, n)
        if n > large_cutoff:
            root = isqrt(n)
            equal_split = root * root == n and root >= a
            assert bool(as_product[n] or equal_split) == (not descriptions[n]), (a, n)
            equal_only += bool(equal_split and not as_product[n])
            tested += 1
        if not as_product[n] and not as_sum[n]:
            isolated += 1

    count_components = sum(components.parent[n] == n for n in range(1, cutoff + 1))
    inactive = cutoff - sum(as_product)
    assert 0 <= inactive - count_components <= sum(as_sum)
    nontrivial_roots = {components.root(n) for n in range(1, cutoff + 1) if as_sum[n]}
    assert count_components == isolated + len(nontrivial_roots)
    assert as_sum.index(1) == 2 * a + 1 and sum(as_sum) == last_sum - 2 * a
    assert sum(as_product[:last_sum + 1]) == len(small_products)
    assert inactive - count_components == last_sum - 2 * a - len(small_products) - len(nontrivial_roots)
    offset = (cutoff + 1) // (a * a) - a + 1
    assert last_sum == a * a + a * offset - 1
    collisions = check_small_products(a, offset, last_sum, small_products)
    if a >= 32:
        assert all(components.root(s) == components.root(high) and colour[s] == colour[high]
                   for s in range(high, upper + 1))
        assert all(components.root(n) == components.root(high) and colour[n] != colour[high]
                   for n in range(1, cutoff + 1) if tail_products[n])
        assert len(nontrivial_roots) <= high - 2 * a + last_sum - upper

    return (a, cutoff, tested, equal_only, count_components, inactive, singles, triples,
            sum(tail_products), offset, len(small_products), collisions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", metavar="a", type=int, nargs="*", default=[8, 13, 20, 32, 53])
    args = parser.parse_args()
    if any(a < 2 for a in args.parameters):
        parser.error("every parameter must be at least 2")
    print("a,N,classified_above_a^(5/2),equal_only,log2_Z,inactive,prime_sum,triple_sum,"
          "tail_products,offset,products_up_to_last_sum,collision_pairs")
    for a in args.parameters:
        print(*check(a), sep=",")


if __name__ == "__main__":
    main()
