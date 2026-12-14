# Balanced products and the first vertex of the infinite component

> **Update, 12 December 2026.** The [later theorem on fixed divisor windows](../product-routes/README.md) answers the converse question left open in this note for fixed rational endpoints at exponent 1/2. The truth of the common subpower assertion remains open. The original note is preserved below.

Fix an integer $a\ge32$. In $E_a$ an edge joins the different sums of two pairs of distinct integer factors, all at least $a$, with the same product. Use all positive integers as vertices, allowing isolated vertices. The interval $[6a+30,\infty)$ belongs to one component $K_a$. Write $m(a)=\min K_a$, and let $F(a)$ be the least integer from which every integer has a strictly larger neighbour. The original two-colour threshold is $S(a)=a^2(m(a)-a-1)$. [Component formula and connected tail](../../papers/sum-product.tex) · [Definition and existence of $F$](../../papers/upward-paths.tex)

The square-root exponent for the original threshold is equivalent to a one-sided covering problem about ordinary products. The converse from $m(a)$ uses a path which may descend many times. The forward construction from products gives an upward edge at **every** sufficiently high vertex, including odd sums. Independently of that conjectural exponent, there are growing families of large finite components below $m(a)$ for every sufficiently large $a$.

## Three equivalent uniform assertions

For $0<\sigma<1/2$ and $\beta>0$, let $P(\sigma,\beta)$ mean that for every sufficiently large **integer** $X$ there are positive integers $d,e$ such that

$$
 X-X^\beta\le de\le X,\qquad
 X^{1/2-\sigma}\le d,e\le X^{1/2+\sigma}.
$$

The threshold for $X$ may depend on the two exponents. Both endpoints are included. Equal factors are allowed.

**Theorem 1.** The following three assertions are equivalent.

1. For every $\varepsilon>0$, $m(a)-2a\ll_\varepsilon a^{1/2+\varepsilon}$, or equivalently $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$.
2. $P(\eta,\eta)$ holds for every $0<\eta<1/2$.
3. For every $\varepsilon>0$, $F(a)-2a\ll_\varepsilon a^{1/2+\varepsilon}$.

In (2) one may also require $P(\sigma,\beta)$ for every positive $\sigma<1/2,\beta>0$, by applying the diagonal assertion with $\eta\le\min(\sigma,\beta)$. The equivalence is unconditional. Each of its three assertions remains a hypothesis here.

### Forcing a product from a path

For an edge $s\longleftrightarrow s+j$, $j>0$, there are positive integers $p,t,u,v$ with

$$
 pt\ge a,\qquad s=2pt+pv+tu,\qquad j=uv,\qquad
 2s+j=(2p+u)(2t+v),\qquad 4aj\le(s-2a)^2.
$$

Indeed the larger sum has the outer pair of factors. If the outer minimum is $pt$, write the inner minimum $(p+u)t$ using their gcd $t$. Coprimality shows that the remaining inner and outer factors are $p(t+v)$ and $(p+u)(t+v)$ with $v>0$. The last inequality follows from $4ptuv\le(pv+tu)^2$. Both displayed factors of $2s+j$ are at most $2(s-2a)$, since $p,t,u,v\ge1$. [Rectangle identity](../../papers/second-order-lower-bound.tex)

Suppose $m(a)-2a\le C a^{1/2+\lambda}$ eventually, with $0<\lambda<1/2$. **Then $P(\sigma,\beta)$ holds for every $\sigma>\lambda$, $\sigma<1/2$, and $\beta>2\lambda$.** For large $X$ put

$$
 B=\lceil(C+2)X^{1/2+\lambda}\rceil,\qquad
 a=\lfloor X/4\rfloor-B,\qquad
 J=\left\lceil32(B+1)^2/X\right\rceil,\qquad
 l=\lfloor(X-J)/2\rfloor .
$$

We have $a\sim X/4$, $J=o(B)$, and $m(a)\le l<6a+30$. Choose a finite path in $K_a$ from $m(a)$ to a vertex at least $6a+30$. Its first passage above $l$ uses an edge $s\le l<s+j$. Since $l-2a\le2B+2$ and $4a\ge X/2$ for large $X$, the edge bound gives $j\le J$. Hence $n=2s+j$ satisfies

$$
 |n-2l|\le j,\qquad X-2J-1\le n\le X.
$$

Each of the two factors of $n$ is $O(B)$. Their product is asymptotic to $X$, so each is also $\gg X/B$. The strict inequalities on $\sigma,\beta$ absorb the constants. This proves (1) implies (2). The choice of cut to the left of $X/2$ supplies the prescribed upper endpoint $X$.

### An upward edge at a prescribed sum

Suppose $P(\sigma,\beta)$ holds. For every fixed $\kappa>0$ with $\sigma+\beta+\kappa<1/6$,

$$
               F(a)-2a\ll_{\sigma,\beta,\kappa}
                         a^{1/2+\sigma+\beta+\kappa}.
$$

Consider $s=2a+D$, where $D\le20a^{2/3}$ and $a$ is large. Write $L=\lceil(7a)^\beta\rceil$, $M=\lceil a^\kappa\rceil$. Apply the covering assertion to $X_i=2s+2iL$, $1\le i\le M$. All $X_i\le7a$ eventually. The prescribed intervals lie in disjoint intervals $[2s+(2i-1)L,\,2s+2iL]$. They supply $M$ distinct products $n_i=d_i e_i$, with $d_i\le e_i$, and with $1\le n_i-2s\le W=2ML$.

Let $Q$ be the least power of two larger than $W$. At most one $n_i$ is divisible by $Q$. At most $\tau(2s)$ of the positive differences divide $2s$, where $\tau$ counts divisors. The elementary bound $\tau(n)\ll_\xi n^\xi$ for every $\xi>0$ follows by bounding $j+1\le p^{j\xi}$ at all sufficiently large primes and absorbing the finitely many remaining primes with fixed constants. Taking $\xi=\kappa/2$ leaves a choice $n=de$ with $Q\nmid n$ and $v=n-2s\nmid2s$.

Remove the full power of two from $d$ to obtain an odd divisor $d'$. This costs a factor less than $Q\le2W$. Put $e'=n/d'$. Uniformly in the indicated range,

$$
 a^{1/2-\sigma-\beta-\kappa}\ll d'\le\sqrt{7a},\qquad
 \sqrt n\le e'\ll a^{1/2+\sigma+\beta+\kappa},\qquad
 v\ll a^{\beta+\kappa}.
$$

The numbers $p=(d'-1)/2$ and $t=(e'-v)/2$ are positive integers. Indeed $d'$ is odd, $e'\equiv n\equiv v\pmod2$, and $e'>v$. Consider the two factor pairs

$$
 ((p+1)t,\ p(t+v)),\qquad (pt,\ (p+1)(t+v)).
$$

Their products agree, and their sums are $(d'e'-v)/2=s$ and $s+v$. The smallest factor is $pt$. Since

$$
 4pt=2s+2v-e'-d'v,
$$

we have $pt\ge a$ whenever $D\ge C_{\sigma,\beta,\kappa}a^{1/2+\sigma+\beta+\kappa}$ with a sufficiently large constant. Equality of the inner factors requires $pv=t$, equivalently $e'=d'v$. That would imply $2s=(d'^2-1)v$, contrary to $v\nmid2s$. The outer factors are strictly ordered. For $D\ge20a^{2/3}$ the elementary large-offset lemma gives an upward edge at every vertex. This proves the quantitative claim and (2) implies (3). Finally, upward iteration from $F(a)$ reaches the connected tail, so $m(a)\le F(a)$ and (3) implies (1). [Large-offset lemma and the original odd-divisor rectangle](../../papers/upward-paths.tex)

**Relation to Chan.** In Section 6, Question 1 of *Finding Almost Squares III*, Chan fixes $0<\alpha\le1/2$ and $0<c_1<c_2\le1$, and asks for a divisor in $[c_1X^\alpha,c_2X^\alpha]$ of an integer in $[X-L,X]$. Conjecture 2 proposes $L=X^\varepsilon$ for every $\varepsilon>0$ and all sufficiently large $X$. Its instance $\alpha=1/2,c_1=1/2,c_2=1$ implies (2), because $d$ and $n/d$ are then between constant multiples of $\sqrt X$. Theorem 1 permits a factor ratio as large as $X^{2\eta}$ at a fixed $\eta$. It establishes the converse for that wider factor interval. Whether the converse extends to Chan’s fixed constants remains open here. [Chan, Section 6, Question 1 and Conjecture 2](https://arxiv.org/pdf/0709.2723#page=6) · [Earlier implication for $m$ on multiples of four](../../papers/upward-paths.tex)

## What the exponent would force at adjacent parameters

**Corollary 2.** Under any of the three equivalent assertions, for each fixed positive integer $h$ the parameters $a$ for which $E_a,E_{a+1},\ldots,E_{a+h}$ have the same full partition into connected components have natural density one. The nonzero increments $m(a+1)-m(a)$ have density zero, and their average over the nonzero increments in $[X,2X)$ tends to infinity. In particular these increments are unbounded.

Fix a small $\zeta>0$. A witness lost from $E_a$ on raising the cutoff to $a+1$ has $pt=a$ in the rectangle above. Its smaller sum is at least $2a+p+t$. If $a$ has no divisor in $[a^{1/2-\zeta},a^{1/2+\zeta}]$, one of $p,t$ exceeds $a^{1/2+\zeta}$. Assertion (3) with exponent $\zeta/2$ shows that both ends of every lost witness already lie above $F(a+1)$, so they are connected in $E_{a+1}$. All other witnesses survive. Replacing lost edges by these paths preserves every component. [Partition criterion for deleted witnesses](../../topics/sum-product/plateaux.md)

For $X\le a<2X$, taking the smaller factor of a split in the displayed range gives a divisor in $(y,z]$, with $y=X^{1/2-\zeta}/2$ and $z=\sqrt{2X}$. For $0<\zeta<1/8$ and large $X$, $2y\le z\le y^2$. Ford’s Theorem 1(v), with $x=2X$ and $u=\log(z/y)/\log y$, bounds the exceptional proportion by $O(u^\delta(\log(2/u))^{-3/2})$ with an absolute constant, where $\delta=1-(1+\log\log 2)/\log 2>0$. For fixed $\zeta$, $u\to\zeta/(1/2-\zeta)$. Letting $\zeta\downarrow0$ gives $o(X)$ exceptions in every such dyadic interval, hence density zero by dyadic summation. A union bound over $h$ translates gives the assertion about blocks. The increments of $m$ are nonnegative because the edge sets decrease with $a$. Their sum in $[X,2X)$ for integral $X$ is $m(2X)-m(X)=2X+o(X)$, while the number of positive terms is $o(X)$. This proves the claim about their average. [Ford, Theorem 1(v), pp. 371–372](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=5)

## Many large finite components below the tail

Put $\gamma=\log(1/\log2)/\log2$, and define

$$
  \Lambda(a)=(\log a)^{\delta/2}(\log\log a)^{-\gamma/2}.
$$

**Theorem 3 (unconditional).** There is an absolute $c>0$ such that, for $T=\lfloor c\Lambda(a)\rfloor$ and all sufficiently large $a$, at least $T/4$ distinct finite components of $E_a$ lie entirely below $m(a)$. Each contains at least $T^2/32$ vertices, including a strictly increasing path of $T$ edges whose endpoint difference is at least $2T^2$. In particular every integer cut between these endpoints is crossed. The endpoint difference measures the span in the integer ordering. The construction gives no comparable lower bound for graph distance in the presence of shortcuts.

**Construction.** Set $R=\lceil\sqrt a\rceil$. For every odd $q\in[2R+6T+3,2R+7T+3]$, take

$$
\begin{split}
 s_h&=(q^2-1)/2-2h(h-1)+(h\bmod2),\\
 x_{h,c'}&=s_h+(-1)^{h-1}c', \qquad
  1\le h\le T+1,\quad c'\in\{0,4,\ldots,4\lfloor T/4\rfloor\}.
\end{split}
$$

For $h\le T$, consecutive terms in a column sum to $n_h=q^2-4h^2=(q-2h)(q+2h)$. Let $d=q-2h,e=q+2h$ and $v=|x_{h,c'}-x_{h+1,c'}|$. This $v$ is positive and odd, and $v\le4h+1+2T$. Both $d-1$ and $e-v$ are at least $2R$. Thus $p=(d-1)/2,t=(e-v)/2$ give $pt\ge a$, and the rectangle used in Theorem 1 realizes precisely these two sums. The inner factors could coincide only for $e=dv$, which is impossible since $1<e/d<2$.

At $h=1$, $s_1=(q^2+1)/2$. For each $c'$ with $c'+4\le T$, reflect $s_1+c'$ first by the map $x\mapsto(q^2-4)-x$, then by $x\mapsto q^2-x$. The composition adds four. The first reflection has gap $5+2c'$ and factors $q-2,q+2$ for the sum of its endpoints. The second has gap $9+2c'$ and factors $q,q$. In both cases $d-1,e-v\ge2R$ for large $T$, and $e\ne dv$. The same rectangle therefore gives genuine edges. All columns lie in one component.

For $c'=0$, $s_h-s_{h+1}=4h\pm1>0$. Reversal gives the stated increasing path since $s_1-s_{T+1}\ge2T(T+1)$. For even $h\in[T/2,T]$, the sets of $x_{h,c'}$ for the different $h$'s lie in disjoint intervals. Consecutive even indices there have $s_h-s_{h+2}=8h+4>2T$. For $T\ge16$ there are at least $T/8$ such even indices, each contributing at least $T/4$ distinct vertices.

**Separating different choices of $q$.** Call an integer cut $l$ crossed if an edge has endpoints $s\le l<t$. The unconditional cut estimate bounds the proportion of crossed cuts in $[2a+U\sqrt a,2a+2U\sqrt a]$ by

$$
  O\!\left(U^2(1+\log U)^\gamma/(\log a)^\delta\right)
$$

uniformly for $1\le U\le(\log a)^{1/4}$. This follows by counting the possible integers $s+t$ in a short interval using their two factors in the rectangle identity. [Cut estimate](../../papers/second-order-lower-bound.tex) · [Uniform product count and final proportion bound](../../papers/short-interval-moment.tex)

Apply this with $U=10T$. For $0<c\le1$ the proportion is $O(c^2)$ with an absolute implied constant for all sufficiently large $a$. Choose $c$ small enough that the **number** of crossed cuts in that band is at most $T\sqrt a/4$. All the anchors $s_1(q)$, and the explicitly constructed vertices, have offsets between $11T\sqrt a$ and $15T\sqrt a$ for large $a$. Indeed $q-2\sqrt a$ is between $6T+O(1)$ and $7T+O(1)$, and the shifts from $q^2/2$ are $O(T^2)$. There is an uncrossed cut with offset between $16T\sqrt a$ and $17T\sqrt a$, since that interval has more cuts than the total number crossed. It separates every anchor component from the infinite tail, and the entire component of each anchor lies below $m(a)$.

There are at least $T/2-1$ anchors. Consecutive anchors are separated by $2q+2\ge4\sqrt a$ integer cuts. These intervening ranges of cuts are disjoint. At most $T/16$ of the ranges can be entirely crossed. Each remaining range contains an uncrossed cut separating the components on its two sides. Consequently at least $T/4$ distinct anchor components occur for large $T$. This proves the theorem.

## Integer certificates

The companion checker uses only the Python standard library. It enumerates products directly to trace paths from the actual first vertex, checks the parity conversion and its degenerate cases, and verifies the finite-component witnesses and their common connectivity by multiplying the four factors. The final construction is also checked at integer cutoffs too large for direct enumeration. Its asymptotic separation uses the cited cut estimate. [Checker](check_balanced.py)

Run from this directory with <code>python -B check_balanced.py</code>. Actual paths for $a=32,53,54,64,100$ supplied 1,240 cut checks. The odd-divisor map produced 20,587 strict witnesses, including 6,796 after stripping powers of two from even factors. It also detected 172 degenerate pairs.

For a directly accessible finite example, take $a=10{,}000$ and $l=20{,}427$. Every edge incident to a sum at most $l$ has witnessing product at most $\lfloor l^2/4\rfloor$. Enumerating strict factor pairs up to this cutoff finds an uncrossed cut at $l$ and 33 non-singleton components below it. The largest has 34 vertices, with least and greatest sums $20{,}393$ and $20{,}427$. For each product the checker joins all its represented sums to one of them, which preserves their component and detects every crossed cut.

| Factor cutoff $a$ | $T$ | Anchors | Distinct constructed edges, summed over anchors |
| --- | ---: | ---: | ---: |
| $10^3$ | 16 | 9 | 756 |
| $10^6$ | 24 | 13 | 2,262 |
| $10^{12}+39$ | 32 | 17 | 5,032 |
| $10^{40}+17$ | 48 | 25 | 15,900 |

An independent AI context reviewed both directions of Theorem 1, the conditioning in Corollary 2, the strict factor checks in Theorem 3, and the argument separating entire components by uncrossed cuts. The uniform equivalence, density consequences and eventual separation have written proofs. Professional peer review and a determination of priority remain outstanding.
