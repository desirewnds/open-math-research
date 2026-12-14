# Why a minimizing witness expires at a genuine jump

This companion derives limiting probabilities for the target $H(a)=6a+30$ from the local sources at revision `4a0e911`. The numbered Theorem 9 and Corollary 10 in the existing PDF concern distinct active witnesses at the typical width and pairs of observations of one witness. Here each qualifying strict jump gets one vote. [Earlier switch laws and their sampling rules](reflected-switches.tex) · [Existing manuscript](crossing-process.pdf)

Let $\alpha=\sqrt5$, $R(a)=2\sqrt{a(5a+30)}$ and $\Delta(a)=B(a)-R(a)$. A physical witness $(P,s)$ consists of a product with strictly distinct inner factors $x<y$ and sum $s=x+y$. It is eligible at $a$ if there are integers $a\le U<L$ with $UL=xy=P$, $a\le x<y$ and $s<H(a)\le U+L$. Write $A_a(P,s)$ for the smallest eligible $U$ and $D(P)$ for the last parameter admitting an outside pair for $P$. At a strict jump $D$, every minimizing witness has $D(P)=D$, by the interval characterization and $s<H(D+1)$. [Witness intervals, Lemma 1](../witness-lifetimes/witness-lifetimes.tex)

## Jump law

Let $X\to\infty$ through integers and $W=W_X\to\infty$ with $\log W=o(\log X)$. Choose $D$ uniformly from
$$
 \{X\le D<2X:B(D)<B(D+1),\ \Delta(D)\le W\}.
$$
With probability tending to one, a single physical witness realizes $B(a)=B(D)$ at every one of the last $\lfloor W^2\rfloor$ integer sites ending at $D$. Its terminal outside pair is unique with probability tending to one. The limiting probabilities are

| Event at the jump | Probability |
| --- | ---: |
| The smaller outside factor equals $D$. The outside sum still reaches $H(D+1)$. | $4/13$ |
| The smaller outside factor is at least $D+1$. The outside sum falls short of $H(D+1)$. | $9/13$ |
| The smallest eligible outside factor changes somewhere on the stated lookback. | $3/13$ |
| Both sides of that change belong to the final consecutive segment with $\Delta\le W$. | $2/13$ |
| The change precedes that segment. | $1/13$ |

Conditional on expiry through the target, each of the six possible integer shortfalls $H(D+1)-(U+L)$ has limiting probability $1/6$. Every change counted in the last three rows leads to expiry through the target, outside a set of vanishing probability. The switch occurs on the edge $n\to n+1$. The case in which this edge straddles entry into the final segment has limiting probability zero.

## Which outside pairs actually terminate

Write a candidate at $D$ as
$$
 U=D+r,\qquad L=5D+k,\qquad j=r+k-30,\qquad h=4r+j.
$$
Here $r,j\ge0$. At width $W$ the height and the two outside offsets are $O(W)$ and
$$
  2\sqrt P-R(D)=h/\alpha+O(W^2/X).
$$
The strict inner target holds on the entire lookback for this witness since $H(a)-s\gg X$ there. An eligible outside pair always puts its smaller factor below the smaller inner factor by strict decrease of $u+P/u$ for $u<\sqrt P$. [Layer representation and offset bounds](../crossing-layers/crossing-layers.tex) · [Interval proof](../witness-lifetimes/witness-lifetimes.tex)

Put $V=\lfloor W^2\rfloor$. Any outside pair supporting this same witness at a site from $D-V$ to $D+1$ has signed offsets $r',k'=O(V)$ relative to $D$. Indeed its local gap is $O(V)$, by $R'(a)=2\alpha+O(X^{-2})$, and moving the origin of the offsets to $D$ costs $O(V)$. Equality of the products gives
$$
 (5r+k-5r'-k')D=r'k'-rk.
$$
Since $V^2=o(X)$, the integral coefficient is zero for large $X$. Equality of the constant terms then leaves just $(r,k)$ and its reflection $(k/5,5r)$. The reflection has integral factors precisely when $5\mid k$. This argument also tests whether a candidate outside pair at $D$ can be succeeded by another pair for its product at $D+1$. [Product polynomial identity](../crossing-layers/crossing-layers.tex) · [Exact switch geometry](reflected-switches.tex)

The displayed outside pair loses eligibility at $D+1$ only if $r=0$ or $0\le j\le5$. The endpoint $j=6$ still reaches $H(D+1)$ at equality. Apart from a fixed finite set of labels, independent of $W$, these alternatives give the following disjoint, sufficient conditions.

- On the floor, $r=0$ and $k=30+h$. For $h\ge150$ an integral reflection would survive at $D+1$. Its outside sum is $6D+k/5$, which reaches $6(D+1)+30$ exactly for $k/5\ge36$. Thus the terminal labels here are precisely $5\nmid k$. The original pair's outside sum still exceeds the next target.
- At the target, $j\in\{0,\ldots,5\}$ and $r>35$. Then $k=30+j-r<0$. A possible reflection has smaller factor $D+k/5<D$, so the displayed pair alone is eligible at $D$ and its product expires there. The shortfall is $6-j$.

All remaining terminal labels have either $r=0$, $h<150$, or $1\le r\le35$, $0\le j\le5$. Each fixed label has $O(\sqrt{XW}\log X)$ incidences by the dyadic denominator count below. In the equal-ratio case $k=5r$, divisibility gives $pq/(q,5)\mid D+r$ and again $p\ll\sqrt X$. The bounded-label total is negligible at the endpoint scale $\sqrt X W^{3/2}\log X$. It covers simultaneous failure of the two inequalities and cases where two outside pairs qualify at the endpoint.

## Counting the two causes

For an outside label let $e=k-5r$ and $z=q/p$ be a positive reduced ratio of either inner factor to $D+r$. The divisibility conditions $p\mid D+r$, $q\mid5D+k$ give one class of $D$ modulo $pq/(q,5)$ precisely for $(q,5)\mid k$. For $5\nmid k$ the weighted sector density is $\kappa=5/(6\zeta(2))=5/\pi^2$, and for $5\mid k$ it is $2\kappa$. Modulo 5 there are 24 primitive residue pairs, 20 with $5\nmid q$ and four with $5\mid q$. The latter each acquire weight five when allowed. Write $\kappa_k$ for this density. [Weighted primitive sector and progression](../crossing-layers/crossing-layers.tex)

For clarity, if $\mathcal L$ is any subset of the two generic families in their $O(W)$ height range, and $v\in[0,1]$ is fixed, the number of physical endpoint witnesses from these labels with $s-2\sqrt P\le vW$ and $s-R(D)\le W$ is
$$
 \frac{(\sqrt2-1)\sqrt X\log X}{\sqrt\alpha}
 \sum_{(r,k)\in\mathcal L}\kappa_k
 \sqrt{\min\{vW,(W-h/\alpha)_+\}}
 +o(\sqrt X W^{3/2}\log X).                                      \tag{1}
$$
To see the normalization, at real $a\in[X,2X)$ the logarithmic length of the slope interval, including both sides of $\sqrt{(5a+k)/(a+r)}$, is $2(\alpha a)^{-1/2}$ times the square root in (1), with uniform error $O(W/X)$. This follows from the exact inner excess $(a+r)(z-\sqrt{(5a+k)/(a+r)})^2/z$. Put $\delta=\sqrt{W/X}$ and truncate $p$ at $C\sqrt X$ with fixed sufficiently large $C$. The sector multiplier is $\kappa_k\log(C\sqrt X\sqrt\delta)=\kappa_k(\frac14\log(XW)+O(1))$. Integration uses $\int_X^{2X}a^{-1/2}\,da=2(\sqrt2-1)\sqrt X$. Replacing $\log(XW)$ by $\log X$ has relative cost $o(1)$. [Sector estimate and angular width, Section 2](../crossing-layers/crossing-layers.tex)

For a fixed slope both ceilings on the affine inner sum cut out an interval in $a$, as $R$ and $2\sqrt{(a+r)(5a+k)}$ are concave. Progression rounding costs one incidence per slope, as does removal of a possible equal inner pair when $e\ne0$. The sector has $O(\sqrt{XW})$ slopes under the stated cutoff. The weighted sector error integrated over $a$ is $O(X\delta)$ per label. The error in the angular length contributes $O(W\log X)$ per label. All are negligible in (1) after summing $O(W)$ labels.

Both generic families have $e\ne0$. The two inner orientations have denominators $p,p'$ with $D+r=gpp'$ for a positive $g\mid e$. The shorter is included under the cutoff. If both appear, both exceed $c_1\sqrt X/W$ since $|e|\ll W$. In each dyadic denominator band $p\asymp T\le C\sqrt X$, a nonempty sector has $T^2\delta\gg1$, by $|q^2-5p^2|\ge1$. Spacing gives $O(T^2\delta)$ slopes, with $O(X/T^2)$ parameters apiece. This costs $O(\sqrt{XW})$ per band per label. Removing the doubled orientations over the top $O(\log(2W))$ bands costs $O(\sqrt X W^{3/2}\log(2W))$. Generic terminal labels have already been distinguished by product, so (1) counts physical pairs. [Denominator factorization and orientation count](../crossing-layers/crossing-layers.tex)

At $v=1$ the height sum has continuous comparison $\int_0^{\alpha W}\sqrt{W-h/\alpha}\,dh=(2\alpha/3)W^{3/2}$. Each fixed arithmetic progression contributes its density times this integral with error $O(\sqrt W)$ by monotonicity. Relative to unit spacing in height, the floor has mean density $4\kappa/5$. For each fixed $j$ at the target, $h=4r+j$ has spacing four. Over the five classes of $r$, four carry $\kappa$ and one carries $2\kappa$. The six target labels $j$ therefore supply total density
$$
  6\cdot\frac14\cdot\frac{4\kappa+2\kappa}{5}
  =\frac{9\kappa}{5}.
$$
This gives the first two probabilities and the uniform shortfall. As a check of the absolute scale, the sum of the two counts is asymptotic to
$$
 \frac{26\,5^{1/4}}{3\pi^2}(\sqrt2-1)\sqrt X\,W^{3/2}\log X,
$$
in agreement with $5\alpha C_5(\sqrt2-1)\sqrt X W^{3/2}\log(XW)$ from the physical endpoint theorem. [Witness lifetimes, Theorem 2](../witness-lifetimes/witness-lifetimes.tex)

## Reflections before the jump

The only switch among generic terminal labels occurs in the target family with $5\mid k$. Set $\ell=-k/5>0$, $n=D-\ell$ and $K=r+\ell=30+j+6\ell$. The two factorizations are
$$
 (n,5(n+K)),\qquad (n+K,5n),\qquad
 D=n+\left\lfloor\frac{K-30}{6}\right\rfloor.
$$
The former is the smallest eligible pair up to $n$, and the latter from $n+1$ through $D$. Indeed the latter already reaches the target at $D$, and the former reaches the target at its own floor $n$. Here $K\ge36$. The switch falls within the lookback since $\ell=O(W)$. If $5\nmid k$ there is a single possible outside pair throughout, by the signed coefficient comparison. The reflected labels have density $6\cdot\frac14\cdot(2\kappa/5)=3\kappa/5$. Dividing by $13\kappa/5$ gives $3/13$. [Original reflected transition and strict one-step cutoff](reflected-switches.tex)

To locate the switch relative to the final width-$W$ segment, put $x=h/(\alpha W)$ and $y=(s-2\sqrt P)/W$. Within the reflected subfamily, (1) applied to intervals of $x$ and to bounds on $y$ gives density $\tfrac34 y^{-1/2}$ on $x,y>0$, $x+y<1$. Indeed its mass below $y=v$ is proportional to $\int\sqrt{\min(v,(1-x)_+)}\,dx$, and $\int_0^1 2\sqrt{1-x}\,dx=4/3$. The residue class changes the constant density of allowed heights, which cancels on normalization. At the old factor's last site,
$$
 \frac{s-R(n)}{W}
 =x+y+\frac{2\alpha\ell}{W}+O(W/X)
 =\tfrac32x+y+O(W/X+1/W),
$$
since $\ell=(r-30-j)/5$ and $h=4r+j$. The inequality $\tfrac32x+y\le1$ retains exactly $2/3$ of the triangle's mass by the substitution $x'=\tfrac32x$. On the minimizing plateau $\Delta=s-R$ decreases. Moving from $n$ to $n+1$ alters the scaled gap by $O(1/W)$, and the limiting density gives the boundary line mass zero. Thus $2/3$ of the switches are within the final segment and $1/3$ precede it.

## Passing from physical endpoints to genuine jumps

A uniform occupied parameter weights a witness by its occupied length. Here the transfer starts with the unweighted terminal labels themselves. Fix one such label $(r,k)$ at $D$ with first gap at most $W$. The signed square sieve bounds the number of its first incidences admitting a different numerical pair with
$$
 P'=(D+r')(5D+k')=x'y',\qquad x'+y'=s+m,\qquad
 |r'|,|k'|,|m|\le C V
$$
by $O_C(\sqrt{XW}\log(2V))$ for fixed $C$. To recover the per-label estimate from the proof, the end denominator bands cost $O(\sqrt{XW}\log(2V))$ for this label. In the middle bands the bound per signed triple sums to $O(\sqrt{XW}/\sqrt{B_0})$ with $B_0=C_1(2V)^6$. This absorbs all $O_C(V^3)$ triples. Either quadratic factor of the discriminant can vanish identically only with $m=0$, for identical outside labels in one case and reflected outside labels in the other. Both represent the same physical pair. Summing over the $O(W)$ first terminal labels gives
$$
 O(\sqrt X W^{3/2}\log(2V))=o(\sqrt X W^{3/2}\log X).
$$
This restricted first-label count is needed to compare the exceptional set with the endpoint mass. The sieve permits signed translations and $W\le X^{1/5}$ holds eventually. [Signed sieve, Section 6](../pell-neighbours/pell-neighbours.tex) · [Earlier transfer for strict jumps of small gap](../witness-lifetimes/jump-variation.md)

For any surviving terminal the outside pair at $D$ works backwards through $D-V$, with its inner sum below the target throughout. A different witness of sum at most $s$ anywhere on this interval has local gap $O(V)$, hence signed offsets relative to $D$ and sum displacement of size $O(V)$. The sieve has removed it. At $D+1$ the original product has expired, and either a sum at most $s$ or a gap at most $W$ would again give an excluded pair. This proves unique minimization throughout the lookback, a strict jump, and an actual width-$W$ run ending at $D$. Distinct surviving terminals yield distinct jumps. Conversely each jump in the sample has at least one terminal minimizer in the counted window, so the exceptional jumps are bounded by the discarded terminal incidences. The rates from (1) therefore transfer with one vote per jump.

## Finite replay and scope

The following check uses exhaustive outside-factor enumeration at eight constructed centers. It tests the reflected threshold $K=35,36$, every target shortfall, and the two placements of a switch at $K=48$. Run the Python block from the repository root with `python -B -X utf8 -` on standard input. The ceiling in each call is exactly $s$ since its supplied width is $s-\lfloor R(a)\rfloor$. [Integer graph enumerator](../crossing-layers/check_layers.py)

~~~python
from fractions import Fraction
from math import gcd, isqrt
import sys
sys.path.insert(0, "research-next/crossing-layers")
from check_layers import by_graph

weights = [sum(gcd(q, 5) for p in range(5) for q in range(5)
               if gcd(gcd(p, q), 5) == 1 and t % gcd(q, 5) == 0)
           for t in (1, 0)]
assert weights == [20, 40]
p, q = 98209, 219602
assert q*q - 5*p*p == -1
for K in (*range(35, 42), 48):
    n = p*((-K*pow(p, -1, q)) % q) + (p**4//(p*q))*(p*q)
    D = n + (K-30)//6
    P = 5*n*(n+K)
    s = q*(n//p) + p*(5*(n+K)//q)
    gap = lambda a: s - isqrt(4*a*(5*a+30))
    for a in range(n-1, D+2):
        rows = by_graph(a, a+1, 5, 30, Fraction(gap(a)))
        if a <= D:
            assert {(u, h) for _, h, u, _, _ in rows} == {(P, s)}
            assert min(a+r for _, _, _, r, _ in rows) == (n if a <= n else n+K)
        else:
            assert not rows
    if K == 48:
        assert gap(D) <= 84 < gap(n+1) <= gap(n) <= 95
    print(K, D-n, gap(n), gap(D))
~~~

The output columns are $K$, $D-n$, $\lceil s-R(n)\rceil$ and $\lceil s-R(D)\rceil$.

~~~text
35 0 65 65
36 1 68 63
37 1 70 65
38 1 72 68
39 1 74 70
40 1 77 72
41 1 79 74
48 3 94 81
~~~

At $K=35$ both outside pairs are eligible at $n$. One loses its floor and the other misses the next target by one. This exhibits the bounded-label exceptions to a unique terminal cause. At $K=36$ the reflection reaches the target at $n+1$ at equality. At $K=48$ the edge $n\to n+1$ precedes the final segment for $W=84$ and lies within it for $W=95$. The graph check covers $n-1$ through $D+1$ at each of the eight centers. The limiting proportions and isolation on the growing $W^2$ interval are analytical deductions. This companion records an independent AI derivation against the cited local proofs. Human peer review, formal verification of these limiting deductions, and academic priority remain open. The sampling hypothesis restricts the result to strict jumps with a subpolynomially growing gap cutoff.
