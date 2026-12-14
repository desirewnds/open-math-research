"""Exact graph checks for minimizing factors and for translated rare endpoints."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import sys

NEIGHBOURS = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(NEIGHBOURS / "linear-tail"), str(NEIGHBOURS / "crossing-layers")]
from check_frontier import first_crossing
from check_layers import by_graph, by_slopes, sum_limit


def low(s, D, b, c, W):
    return s <= sum_limit(D, b, c, W)


def phase_error_bound(D, s, r, k, b):
    drift = s-isqrt(4*b*D*D)
    return Fraction(drift*drift+4*abs(r*k), 4*D)


def check_motion(D, s, first, E, S, second, b, margin):
    P, r, k = first
    PP, rr, kk = second
    d, dd = isqrt(s*s-4*P), isqrt(S*S-4*PP)
    increment = S-s
    assert increment > 0 and d*d == s*s-4*P and dd*dd == S*S-4*PP
    # Real and sqrt(b) coefficients in the exact phase identity at both ends.
    for n, total, gap, u, v in ((D,s,d,r,k), (E,S,dd,rr,kk)):
        assert (gap*gap, 0) == (
            -4*n*(2*b*n+b*u+v)+total*total+4*b*n*n-4*u*v,
            4*n*total-4*n*total)
    base = b*increment*increment
    f = isqrt(base)
    nearest = f if 4*base < (2*f+1)**2 else f+1
    phase_lower = Fraction(abs(nearest*nearest-base), nearest+f+1)
    assert phase_lower > 0
    residual = (phase_error_bound(D,s,r,k,b)+phase_error_bound(E,S,rr,kk,b)
                + Fraction(d*d*(E-D),4*D*E))
    change_term = Fraction((d+dd)*abs(d-dd), 4*E)
    assert phase_lower <= residual+change_term
    x, y = (s-d)//2, (s+d)//2
    xx, yy = (S-dd)//2, (S+dd)//2
    nested = (x-xx > margin and yy-y > margin) or (xx-x > margin and y-yy > margin)
    assert nested == (abs(dd-d) > increment+2*margin)
    return nested, phase_lower > residual


def collision(D, s, first, E, S, second, b):
    P, r, k = first
    PP, rr, kk = second
    d = isqrt(s*s-4*P)
    differ = isqrt(S*S-4*PP)
    A = D+r
    f = min(((s-d)//2, (s+d)//2), key=lambda x: (A//gcd(A,x), x))
    g = gcd(A, f)
    p, q = A//g, f//g
    t, m = E-D, S-s
    rp, kp = t+rr, b*t+kk
    pq = p*q
    slope_delta = q*q-b*p*p
    intercept = r*q*q+k*p*p+m*pq
    F1 = intercept-rp*q*q-kp*p*p
    F2 = b*intercept-kp*q*q-b*b*rp*p*p
    offset = (q*q+b*p*p)*intercept-2*pq*pq*(kp+b*rp)
    z = slope_delta*slope_delta*D+offset
    v = slope_delta*pq*differ
    J = 4*pq*pq*F1*F2
    assert slope_delta and (z-v)*(z+v) == J
    if J:
        other_factor, rem = divmod(J, z-v)
        assert not rem and other_factor+z-v-2*offset == 2*slope_delta*slope_delta*D
        return False
    for factor, left, right in ((F1,rp-r,kp-k), (F2,kp-b*r,b*b*rp-b*k)):
        if factor == 0:
            assert left % p == right % q == 0
            if left == right == 0:
                assert m == 0 and (P,s) == (PP,S)
            else:
                assert (left//p, right//q) != (0,0)
    return True


def check_block(X, b, c):
    minima = [first_crossing(a,b,c)[0] for a in range(X,2*X+1)]
    assert all(first <= second for first,second in zip(minima,minima[1:]))
    W = max(s-isqrt(4*a*(b*a+c)) for a,s in enumerate(minima,X))
    events = by_graph(X,2*X+1,b,c,Fraction(W))
    assert events == by_slopes(X,2*X+1,b,c,Fraction(W))
    by_site = defaultdict(list)
    for a,s,P,r,k in sorted(events):
        by_site[a].append((s,P,r,k))
    winners = {}
    for i,s in enumerate(minima):
        a = i+X
        assert min(row[0] for row in by_site[a]) == s
        if i+1 < len(minima) and s < minima[i+1]:
            winners[a] = [(P,r,k) for total,P,r,k in by_site[a] if total == s]
    jumps = sorted(winners)
    totals = Counter()
    signature = sha256()
    for D in jumps:
        totals["tied"] += len({w[0] for w in winners[D]}) > 1
    for D,E in zip(jumps,jumps[1:]):
        s,S = minima[D-X],minima[E-X]
        margins = []
        for first,second in product(winners[D],winners[E]):
            nested, certified = check_motion(D,s,first,E,S,second,b,2)
            margins.append(nested)
            totals["comparisons"] += 1
            totals["positive"] += certified
        totals["nested"] += all(margins)
        signature.update(f"{D} {E} {s} {S} {int(all(margins))}\n".encode())
    rare = [D for D in jumps if low(minima[D-X],D,b,c,Fraction(2))]
    for i,D in enumerate(rare):
        for E in rare[i+1:]:
            if E-D > 20:
                break
            for first,second in product(winners[D],winners[E]):
                for left,right,one,two in ((D,E,first,second),(E,D,second,first)):
                    singular = collision(left,minima[left-X],one,right,minima[right-X],two,b)
                    totals["singular" if singular else "nonsingular"] += 1
    if len(rare) > 2:
        gaps = [v-u for u,v in zip(rare,rare[1:])]
        assert sum(gaps) == rare[-1]-rare[0] < X
        for j,D in enumerate(rare[1:-1],1):
            nearest = min(abs(E-D) for E in rare if E != D)
            assert nearest == min(gaps[j-1:j+1])
    print(f"X={X} b={b} c={c} checked_sites={len(minima)} jumps={len(jumps)} "
          f"tied_products={totals['tied']} certificate_comparisons={totals['comparisons']} "
          f"all_choices_nested_margin_2={totals['nested']} forced_nonzero={totals['positive']} "
          f"rare={len(rare)} nonzero_J={totals['nonsingular']} zero_J={totals['singular']} "
          f"sha256={signature.hexdigest()}")
    return totals


def recurrence():
    b,c,p,q = 5,30,17,38
    sites = (83708,84354)
    sums = (374367,377256)
    for D,s in zip(sites,sums):
        P = D*(b*D+c)
        d = isqrt(s*s-4*P)
        assert D % p == 0 and (b*D+c) % q == 0
        assert d > 0 and d*d == s*s-4*P and s == q*(D//p)+p*((b*D+c)//q)
        rows = by_graph(D,D+1,b,c,Fraction(1,10))
        assert rows == {(D,s,P,0,c)}
        assert isqrt(4*(D+1)*(b*(D+1)+c)) >= s
        assert first_crossing(D,b,c)[0] == s < first_crossing(D+1,b,c)[0]
    D,E = sites
    s,S = sums
    assert E-D == p*q and S-s == q*q+b*p*p
    assert collision(D,s,(D*(b*D+c),0,c),E,S,(E*(b*E+c),0,c),b)
    print(f"Distinct rare jumps at {D} and {E} have a zero collision invariant, "
          f"shift={E-D}, sum change={S-s}, width=1/10.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = Counter()
    for case in ((768,2,0),(1024,3,7),(2048,5,30),(1536,8,7)):
        counts.update(check_block(*case))
    assert counts["tied"] and counts["positive"] and counts["nonsingular"] and counts["nested"]
    recurrence()
