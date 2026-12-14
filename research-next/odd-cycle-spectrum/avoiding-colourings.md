# How many colourings avoid a monochromatic sum and product?

Let $S(a)$ be the least $N$ for which every two-colouring of $[1,N]$ makes $x+y$ and $xy$ monochromatic for some integers $a\le x<y$ with both outputs at most $N$. Set $N=S(a)-1$ and let $Z(a)$ count the avoiding colourings of this interval, with the two colours labelled. Logs without a subscript are natural. Write $\pi(t)$ for the number of primes at most $t$ and set

$$
P(a,N)=\sum_{k=1}^{a-1}\pi(N/k),\qquad
T(a)=\sum_{k=1}^{a-1}{\pi((a-1)/k)+2\choose3}.
$$

**Theorem.** As $a\to\infty$,

$$
\log_2 Z(a)=P(a,N)+T(a)+O(a^{5/2}),\qquad
\log_2 Z(a)-P(a,N)\sim\frac{\zeta(3)}6\,\frac{a^3}{(\log a)^3}.
$$

Put $\rho=\log(3/2)$. Then $\log_2 Z(a)/N\to\rho$. Among all avoiding colourings, the smallest possible fraction of vertices in the larger colour class tends to $1-\rho$, approximately $0.594535$. For a uniformly chosen avoiding colouring that fraction converges in probability to $1-\rho/2$, approximately $0.797267$.

## Counting independent choices

Join $x+y$ and $xy$ in $[1,N]$ for each admissible pair. This graph is bipartite at $N=S(a)-1$. Each connected component, including a single isolated vertex, has two labelled proper colourings. Thus $\log_2 Z(a)$ equals the number of components.

Let $A$ be the set of integers that occur as a sum on some edge, $P$ the set that occur as a product, and $I$ the set of isolated vertices. Let $Q=N-|P|$. Every nontrivial component contains at least one vertex of $A$, whereas $Q=|I|+|A\setminus P|$. Both the number of nontrivial components and $|A\setminus P|$ lie in $[0,|A|]$, so

$$
\big|\log_2 Z(a)-Q\big|\le |A|.
$$

We use the established bounds $a^3\le N\le2a^3$ for sufficiently large $a$ and $N/a^3\to1$. Since $xy-a(x+y-a)=(x-a)(y-a)\ge0$, every sum in $A$ is at most $a+N/a$. In particular $|A|=O(a^2)$. For $a\ge2$ the product bounds the sum for every admissible pair, hence $Q$ counts exactly the $n\le N$ that admit no factorization $n=xy$ with $a\le x<y$. [Square divisibility of a two-colour sum–product Ramsey number, Theorem 3 and Corollary 4](../../papers/sum-product.tex)

## The integers without an admissible factorization

**Lemma.** If $n>a^{5/2}$ and $n$ is not a square, then $n$ has no admissible factorization precisely when it has one of the following forms.

1. $n=kp$ with $k<a$ and $p$ prime.
2. $n=kp_1p_2p_3$ with prime factors $p_1\ge p_2\ge p_3$ and $kp_1<a$. The primes may be equal.

In the first case the side of any factorization that omits the occurrence of $p$ is at most $k$. In the second case at least one side contains at most one of the three marked prime occurrences and is at most $kp_1$. These arguments work at every $n$.

Conversely, suppose that $n$ is as in the lemma, the first form is absent, and there is no admissible factorization. Every prime factor of $n$ is less than $a$, since otherwise it and its complementary divisor would both be at least $a$. They would be distinct because $n$ is not a square. There are at least three prime factors counted with multiplicity since $n>a^2$. Order them $p_1\ge p_2\ge p_3\ge\cdots$ and put $z=n/a^2$. If $p_3\le z$, start at $p_1$ and multiply successively by $p_3,p_4,\dots$, omitting $p_2$. The final product $n/p_2$ exceeds $a$. The first intermediate product $d\ge a$ satisfies $d<az=n/a$. Thus $d,n/d$ give an admissible factorization. It follows that $p_2p_3>z^2>a$. The factorization $(kp_1,p_2p_3)$, with $k=n/(p_1p_2p_3)$, now gives $kp_1<a$.

For $n>a^2$ each description, when present, is unique. In the first form $p=n/k>a$ exceeds $k$, so $p$ is the largest prime factor. In the second, $p_3=n/(kp_1p_2)>nk/a^2>k$, so the three primes are the three largest counted with multiplicity. All prime factors in the second form are below $a$, which also proves disjointness at $n>a^2$.

The sum $P(a,N)$ counts all representations of the first form through $N$. For each $k$ the multiset count in $T(a)$ counts exactly the triples permitted by the second form. Each represented integer is at most $(a-1)^3/k^2<a^3\le N$. All exceptional squares together contribute at most $\sqrt N$ missing integers. The lemma leaves at most $a^{5/2}$ other integers unclassified. At $n\le a^2$ there are at most $O((1+\log n)^3)$ representations of either form combined, by choosing at most three prime occurrences from the factorization of $n$. The total error due to multiplicity is therefore $O(a^2(1+\log a)^3)$. These estimates give $Q=P(a,N)+T(a)+O(a^{5/2})$.

## Asymptotics of the prime sums

The prime number theorem $\pi(x)\sim x/\log x$ applies uniformly at $x=N/k$ for $1\le k<a$, since $N/a\to\infty$. The positive integrand $1/(t\log(N/t))$ decreases on $[1,a]$ for large $a$. Comparison with its integral gives

$$
\frac{P(a,N)}N
=(1+o(1))\sum_{k<a}\frac1{k\log(N/k)}
=(1+o(1))\left(\log\frac{\log N}{\log(N/a)}
+O\big(1/\log(N/a)\big)\right)\longrightarrow\log(3/2).
$$

For fixed $k$ the $k$th summand of $T(a)$ divided by $a^3/(\log a)^3$ tends to $1/(6k^3)$. On $k\le\sqrt a$, the bound $\pi((a-1)/k)\ll a/(k\log a)$ shows that the normalized nonzero summands are $O(k^{-3})$. On $k>\sqrt a$ their unnormalized sum is $O(\sum_{k>\sqrt a}(a/k)^3)=O(a^2)$. Consequently $T(a)\sim\zeta(3)a^3/(6(\log a)^3)$ by summation of the limits. The error of order $a^{5/2}$ is smaller than this term. The subtraction of the full prime sum $P(a,N)$ in the theorem is essential to the stated constant. [Selberg's proof of the prime number theorem, equation (1.1)](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf#page=2) · [Avigad, Donnelly, Gray and Raff, Section 1, for the equivalent prime-counting formulation](https://arxiv.org/abs/cs/0509025)

## A colour forced on most products

Put $H=6a+30$ and $U=\lfloor N/(a+2)\rfloor$. Every proper two-colouring assigns one colour to every sum in $[H,U]$. Indeed the finite tail lemma connects these sums by steps between two factorizations of the same product at most $N$, and each step preserves the colour of the sum. Let $G$ be the set of products having at least one representing sum in this interval. All of $G$ has the opposite colour and is contained in a single component. [Square divisibility, finite tail lemma](../../papers/sum-product.tex)

We have $|P\setminus G|=O(a^2)$. Sums below $H$ give $O(a^2)$ factor pairs in total. Every sum above $U$ lies at most at $a+N/a$, so there are at most $a+2N/(a(a+2))+2=O(a)$ such sums. For any of their representing pairs $x<y$ one has $x<2N/(x+y)<2(a+2)$ since $x+y>U$. Thus each high sum has $O(a)$ candidate pairs. It follows that

$$
|G|=N-Q+O(a^2),\qquad |I|=Q+O(a^2),\qquad
N-|G|-|I|=O(a^2).
$$

Here $G$ and $I$ are disjoint. Since $Q/N\to\rho<1/2$, the colour of $G$ is the majority colour for sufficiently large $a$. Assigning all isolated vertices the other colour attains majority size $|G|+O(a^2)$. Under the uniform measure on labelled avoiding colourings, conditional on the colour of $G$, the colours on the isolated vertices are independent fair bits. The contribution of these vertices to the majority therefore has mean $|I|/2$ and variance $|I|/4$. The remaining vertices change its size by at most $O(a^2)=o(N)$ in every outcome. Chebyshev's inequality gives the asserted convergence in probability.

## How many independent choices the graph removes

**Proposition.** Let $m(a)$ be the least sum in the unbounded component of the equal-product graph and $D=m(a)-2a$. For the same $N$ and $Q$ as above,

$$
Q-\log_2 Z(a)
=a^2+aD-\tfrac14D^2+
O\left(a+D+\frac{D^3\log(2D)}{a}\right)
=a^2+aD-\tfrac14D^2+o(D^2).
$$

The product-inactive count $Q$ uses the exact integers $n\le N$ with no admissible factorization. The coarser prime-counting approximation to $Q$ in the first theorem has a larger error.

Write $L=a+\lfloor N/a\rfloor$. The identity $N=a^2(a+D-1)-1$ gives $L=a^2+aD-1$. Every sum in $[2a+1,L]$ is active by the representation $(a,s-a)$, so $A$ is exactly this interval. Write $P_L=|P\cap[1,L]|$ and let $r$ count the nontrivial components. Their number is $O(a)$, since the single component containing $[H,U]$ accounts for all but $O(a)$ possible sums at the two ends of $A$. All products exceed $2a$, so the component count gives the exact identity

$$
Q-\log_2 Z(a)=|A\setminus P|-r=L-2a-P_L-r.
$$

A pair counted in $P_L$ has factors $a+i,a+j$ with $0\le i<j$ and $a(i+j)+ij\le aD-1$. The larger triangle $i+j\le D-1$ contains exactly $\lfloor D^2/4\rfloor$ such ordered offsets before the product inequality is imposed. Put $J=\lceil D^2/(4a)\rceil$. All rows $i+j\le D-1-J$ satisfy the product inequality since $ij\le D^2/4$. The omitted boundary rows cost at most $O(D+D^3/a)$ pairs.

To pass from pairs to distinct products, count collisions between different pairs with the same product. Ordering the four factors and reducing the ratio of the two smallest gives $pt<qt<ph<qh$ for integers $p<q$, with $(p,q)=1$ and $t<h$. All four factors lie in $[a,a+D]$. Thus $p(h-t)\le D$, $p\le D$ and $q/p\le1+D/a$. For fixed $p$ there are at most $pD/a$ choices for $q$. Both $t$ and $h$ lie in the same interval $[a/p,(a+D)/p]$ of length $D/p$. Therefore the number of collisions is at most

$$
\sum_{p\le D}\frac{pD}{a}\left(1+\frac{D}{p}\right)^2
\ll \frac{D^3\log(2D)}{a}.
$$

If one product occurs $b$ times, counting pairs in place of products overcounts by $b-1\le {b\choose2}$. This yields $P_L=D^2/4+O(D+D^3\log(2D)/a)$ and proves the first estimate. Finally $D/\sqrt a\to\infty$ and $D\ll a^{2/3}$, so each error is $o(D^2)$. [Second-order lower bound](../../papers/second-order-lower-bound.tex) · [Component identity and explicit upper bound](../../papers/sum-product.tex)

## Verification

Run the following from this directory with standard Python 3.

    python -B check_entropy.py 8 13 20 32 53 72 100

The checker enumerates the original graph and both prime descriptions, verifies their disjointness and uniqueness above $a^2$, and compares the tail to a separate breadth-first bipartition for $a\ge32$. This run classified 1,917,360 integers above $a^{5/2}$ across the seven parameters, including 402 cases whose only split into factors at least $a$ has equal factors. It also verifies the exact component identity, counts the pairs under the product cutoff and independently reconstructs their collisions from coprime rectangles. For $a=100$ one obtains $N=1,279,999$, $\log_2 Z(a)=608,694$, $Q=621,179$, $D=29$ and $P_L=199$, with two colliding pairs of representations. The general arguments have an independent AI proof review. Human mathematical review and priority remain open. [Finite checker](check_entropy.py)
