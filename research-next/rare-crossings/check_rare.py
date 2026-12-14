"""Finite arithmetic tests for the small-gap count and the distribution of Pell orbits."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt


def ceil_div(n, d):
    return -(-n // d)


def graph_sources(a, b, c, width):
    """All crossings from the one possible small sum. None denotes width 1/sqrt(b)."""
    H = (b+1)*a+c
    base = 4*a*(b*a+c)
    s = isqrt(base)+1
    if width is None:
        # b*(s - 1/sqrt(b))^2 <= b*base
        left = b*(s*s-base)+1
        inside = left*left <= 4*b*s*s
    else:
        inside = (width.denominator*s-width.numerator)**2 <= width.denominator**2*base
    if not inside or s >= H:
        return []
    cap = (s*s-1)//4
    edges = []
    u = a
    while 2*u < H and u*(H-u) <= cap:
        for v in range(H-u, cap//u+1):
            d = isqrt(s*s-4*u*v)
            if d > 0 and d*d == s*s-4*u*v and (s-d) % 2 == 0:
                x, y = (s-d)//2, (s+d)//2
                if x >= a:
                    assert x < y and u < v and x*y == u*v and s < H <= u+v
                    edges.append((s, d, u, v))
        u += 1
    return edges


def endpoint_solutions(X, Y, b, c, D):
    """Enumerate primitive ratios, then one congruence per ratio; X <= a < Y, d <= D."""
    upper_p = isqrt((b if c == 0 else 1)*(Y-1))
    for p in range(1, upper_p+1):
        center = isqrt(b*p*p)
        radius = ceil_div((D+c)*p, X)+1
        for q in range(max(1, center-radius), center+radius+1):
            g = gcd(q, b)
            if gcd(p,q) != 1 or c % g:
                continue
            if c == 0 and q*q <= b*p*p:
                continue
            # |q/p - sqrt(b)| <= (D+c)/X is necessary.
            lo, hi = q*X-(D+c)*p, q*X+(D+c)*p
            target = b*(X*p)**2
            if hi*hi < target or (lo > 0 and lo*lo > target):
                continue
            modulus = q//g
            residue = (-(c//g)*pow((b//g)*p, -1, modulus)) % modulus
            start = p*residue
            period = p*modulus
            for a in range(start+ceil_div(X-start, period)*period, Y, period):
                assert a % p == 0 and (b*a+c) % q == 0
                x, y = q*(a//p), p*((b*a+c)//q)
                d = abs(y-x)
                if not (1 <= d <= D and min(x,y) >= a and x+y < (b+1)*a+c):
                    continue
                other_p = a//gcd(y,a)
                if c and (p,x) > (other_p,y):
                    continue
                content = gcd(a//p,(b*a+c)//q)
                assert a == content*p*other_p and (c == 0 or c % content == 0)
                assert x*y == a*(b*a+c)
                yield a, x+y, d


def by_ratios(X, Y, b, c, width):
    max_base = 4*(Y-1)*(b*(Y-1)+c)
    max_s = isqrt(max_base)+1
    D = isqrt(2*max_s*width.numerator//width.denominator)
    result = {}
    for a, s, d in endpoint_solutions(X, Y, b, c, D):
        if (s*width.denominator-width.numerator)**2 <= 4*width.denominator**2*a*(b*a+c):
            assert a not in result
            result[a] = (s,d)
    return result


def finite_graph_checks():
    width = Fraction(1,8)
    total_parameters = hits = 0
    for b,c in ((2,0),(2,1),(2,2),(5,30),(8,1),(12,6)):
        for X in (2**14, 2**18):
            truth = {}
            for a in range(X,2*X):
                edges = graph_sources(a,b,c,width)
                if edges:
                    assert len(edges) == 1 and edges[0][2:] == (a,b*a+c)
                    truth[a] = edges[0][:2]
            assert truth == by_ratios(X,2*X,b,c,width)
            print(f"graph and ratios b={b} c={c} X={X} w=1/8 hits={len(truth)}")
            total_parameters += X
            hits += len(truth)
    print(f"parameter-wise comparisons={total_parameters}, total hits={hits}")

    extra = Counter()
    first = None
    for b,c in ((2,0),(2,1),(5,0),(5,30)):
        for a in range(1,8193):
            for s,d,u,v in graph_sources(a,b,c,None):
                if (u,v) != (a,b*a+c):
                    extra[b,c] += 1
                    if b == 5 and c == 30 and first is None:
                        first = (a,s,d,u,v)
    assert first is not None
    print(f"width=1/sqrt(b) extra outer witnesses through 8192: {dict(sorted(extra.items()))}")
    print(f"first such original-target witness (a,s,d,u,v)={first}")


def prime_powers(n):
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            yield p,e
        p += 1
    if n > 1:
        yield n,1


def local_constant(b, c):
    """Return kappa * zeta(2), without a floating point evaluation."""
    answer = Fraction(1)
    for p,e in prime_powers(b):
        unit = Fraction(p-1,p)
        k = 0
        while k < e and c % p**(k+1) == 0:
            k += 1
        factor = unit*(1+unit*min(k,e-1)+(k==e))
        answer *= factor/(1-Fraction(1,p*p))
    return answer


def check_constants():
    cases = 0
    for b in (2,3,5,6,8,12,18,20,27,45):
        primitive_density = Fraction(1)
        for p,e in prime_powers(b):
            primitive_density *= 1-Fraction(1,p*p)
        for c in range(b+1):
            finite = sum(gcd(q,b) for p in range(b) for q in range(b)
                         if gcd(gcd(p,q),b)==1 and c % gcd(q,b)==0)
            assert Fraction(finite,b*b)/primitive_density == local_constant(b,c)
            cases += 1
    assert local_constant(2,0)==Fraction(4,3) and local_constant(5,30)==Fraction(5,3)
    print(f"local density versus independent residue classes: {cases} cases")


def multiply(z, w, b):
    x,s = z
    u,v = w
    return x*u+b*s*v, x*v+s*u


def sign(z, b):
    x,s = z
    if s == 0:
        return (x>0)-(x<0)
    if x == 0 or (x>0) == (s>0):
        return 1 if s>0 else -1
    norm = x*x-b*s*s
    assert norm != 0
    return 1 if (norm>0) == (x>0) else -1


def in_period(z,T,unit,b):
    return sign((z[0]-T,z[1]),b) >= 0 and sign((z[0]-T*unit[0],z[1]-T*unit[1]),b) < 0


def norm_representatives(b,c,d,unit):
    """One complete strip sqrt(|n|) <= x+s*sqrt(b) < unit*sqrt(|n|)."""
    n = c*c-b*d*d
    u,v = unit
    assert n and u*u-b*v*v == 1
    upper = isqrt(v*v*n-1) if n > 0 else isqrt((u*u*(-n)-1)//b)
    for s in range(0 if n>0 else 1,upper+1):
        square = n+b*s*s
        if square >= 0:
            x = isqrt(square)
            if x*x == square and (x-c) % (2*b) == 0:
                yield x,s


def orbit_checks():
    for b,c,unit in ((2,0,(3,2)),(5,30,(9,4)),(8,1,(17,6))):
        D = 512
        X = 4*(D+1)**2
        T = 4*b*X+2*c
        lifted = {}
        for d in range(1,D+1):
            for z in norm_representatives(b,c,d,unit):
                while sign((z[0]-T,z[1]),b) < 0:
                    z = multiply(z,unit,b)
                assert in_period(z,T,unit,b)
                a,rem = divmod(z[0]-c,2*b)
                assert rem==0 and z[1]*z[1] == 4*a*(b*a+c)+d*d
                assert a not in lifted
                lifted[a] = (z[1],d)
        bound = (unit[0]+(isqrt(b)+1)*unit[1])*(X+c+2)
        ratios = {}
        for a,s,d in endpoint_solutions(X-2,bound,b,c,D):
            if in_period((2*b*a+c,s),T,unit,b):
                assert a not in ratios
                ratios[a] = (s,d)
        assert ratios == lifted
        cuts = []
        cur = (1,0)
        for _ in range(3):
            cur = multiply(cur,unit,b)
            cuts.append(tuple(entry*T**4 for entry in cur))
        bins = [0]*4
        for a,(s,d) in ratios.items():
            z = (2*b*a+c,s)
            z2 = multiply(z,z,b)
            z4 = multiply(z2,z2,b)
            index = sum(sign((z4[0]-x,z4[1]-y),b)>=0 for x,y in cuts)
            bins[index] += 1
        print(f"full Pell period b={b} c={c} d<=512: {len(lifted)} representatives, quartiles={bins}")


def large_blocks():
    width = Fraction(1,8)
    for b,c in ((5,0),(5,30)):
        for exponent in (24,30):
            X = 2**exponent
            events = by_ratios(X,2*X,b,c,width)
            digest = sha256()
            for a,(s,d) in sorted(events.items()):
                digest.update(f"{a} {s} {d}\n".encode("ascii"))
            print(f"b={b} c={c} X=2^{exponent} w=1/8 count={len(events)} sha256={digest.hexdigest()}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with integer assertions enabled.")
    check_constants()
    finite_graph_checks()
    orbit_checks()
    large_blocks()
