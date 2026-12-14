"""Exact finite checks for the distinct-layer collision sieve. Standard library only."""
from fractions import Fraction
from itertools import product


def discriminant_coefficients(b, d, r, k, h):
    """Descending coefficients of z^2 times one sixteenth of the discriminant."""
    return (
        r*k,
        -h*(k+b*r),
        b*h*h-(k+b*r)*d+k*k+b*b*r*r,
        b*h*(2*d-b*r-k),
        b*(d-b*r)*(d-k),
    )


def discriminant_checks():
    evaluations = degenerate = reflections = 0
    for b in (2, 3, 5, 8, 12):
        for d, r, k, h in product(range(-2, 3), repeat=4):
            coeff = discriminant_coefficients(b, d, r, k, h)
            # Compare the products x(bx+d) and (x+r)(bx+k) coefficient by coefficient.
            same_product = (d, 0) == (k+b*r, r*k)
            same_offsets = r == 0 and k == d
            reflected = b*r == d and k == 0
            assert same_product == (same_offsets or reflected)
            assert (not any(coeff)) == (h == 0 and same_product)
            degenerate += not any(coeff)
            reflections += h == 0 and reflected and not same_offsets
            for z in (Fraction(5, 3), Fraction(13, 9)):
                u, v = z+b/z, d/z+h
                linear = 2*u*v-4*(k+b*r)
                direct = linear**2-4*(u*u-4*b)*(v*v-4*r*k)
                factored = (v-r*u)*(b*v-k*u)+(k-b*r)**2
                polynomial = sum(c*z**(4-i) for i,c in enumerate(coeff))
                assert direct*z*z == 16*factored*z*z == 16*polynomial
                evaluations += 1
    print(f"discriminant: {evaluations} rational evaluations, "
          f"{degenerate} zero polynomials, {reflections} distinct reflections")


def prime_field_checks():
    tested = 0
    for prime in (5, 7, 11, 13, 17, 19):
        residues = {x*x % prime for x in range(prime)}
        for leading, linear, constant in product(residues-{0}, range(prime), range(prime)):
            discriminant = linear*linear-4*leading*constant
            if discriminant % prime == 0:
                continue
            values = [(leading*x*x+linear*x+constant) % prime for x in range(prime)]
            passed = sum(value in residues for value in values)
            assert 2*passed == prime-1+values.count(0) <= prime+1
            tested += 1
    print(f"quadratic sieve: {tested} nonsingular polynomials over 6 prime fields")

    tested = 0
    for prime in (43, 47, 53, 59, 61):
        for b, d, r, k, h in ((2, 0, 2, -1, 0), (5, 30, 0, 31, 0),
                              (5, 30, 0, 30, -1), (3, -2, -1, 1, 2)):
            coeff = discriminant_coefficients(b, d, r, k, h)
            assert any(c % prime for c in coeff)
            bad = 0
            for p, q in product(range(prime), repeat=2):
                cleared = sum(c*q**(4-i)*p**i for i,c in enumerate(coeff))
                if p*q*(q*q-b*p*p)*cleared % prime == 0:
                    bad += 1
            assert bad <= 8*prime
            # Bad pairs have weight 1 and good pairs have weight (prime+1)/(2*prime).
            twice_prime_weight = 2*prime*bad+(prime+1)*(prime*prime-bad)
            assert 2*twice_prime_weight <= 3*prime**3
            tested += 1
    print(f"local sieve density: {tested} full residue-pair tables have mean <= 3/4")


def graph_collision(a, b, c, width, witnesses, relation="distinct"):
    target = (b+1)*a+c
    boundary_squared = 4*a*(b*a+c)
    sums, layers, products = [], [], []
    for outer, inner in witnesses:
        u, v = outer
        x, y = inner
        s = x+y
        assert a <= u < v and a <= x < y and s < target <= u+v
        assert x*y == u*v and s*s > boundary_squared
        assert 0 < s-width and (s-width)**2 <= boundary_squared
        r, k = u-a, v-b*a
        sums.append(s)
        layers.append(b*r+k-c)
        products.append((b*r+k, r*k))
    first, second = (witness[0] for witness in witnesses)
    if relation == "reflected":
        assert first != second and b*first[0] == second[1] and b*second[0] == first[1]
    elif relation == "same outer":
        assert first == second and sums[0] != sums[1]
    else:
        assert relation == "distinct"
    assert (products[0] == products[1]) == (relation != "distinct")
    details = ", ".join(f"{u}*{v}={x}*{y}" for (u,v),(x,y) in witnesses)
    print(f"graph: a={a} b={b} c={c} width={width} layers={tuple(layers)} "
          f"sums={tuple(sums)}; {details}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Integer assertions must be enabled.")
    discriminant_checks()
    prime_field_checks()
    graph_collision(54, 5, 30, 1, (((54, 300), (120, 135)), ((54, 301), (126, 129))))
    graph_collision(20, 5, 30, 2, (((20, 130), (50, 52)), ((20, 132), (48, 55))))
    graph_collision(20, 2, 0, 3, (((20, 42), (24, 35)), ((22, 39), (26, 33))))
    graph_collision(26, 2, 0, 2, (((26, 54), (36, 39)), ((28, 50), (35, 40))))
    graph_collision(20, 2, 0, 3, (((20, 42), (28, 30)), ((20, 42), (24, 35))), "same outer")
    graph_collision(20, 2, 0, 2, (((20, 42), (28, 30)), ((21, 40), (28, 30))), "reflected")
