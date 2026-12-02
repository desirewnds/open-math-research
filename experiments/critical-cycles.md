# Critical odd cycles at the two-colour threshold

Let $a\ge32$, $M=S(a)=a^2k$, $m=a+k+1$, and $v=a(k+1)$.
Write $G$ for the ordinary sum–product graph on $[1,M]$. Its edges are
the unordered pairs $\{x+y,xy\}$ for $a\le x<y$ with both endpoints at
most $M$. The equal-product graph on sums and its tail component $K$
are used only to justify the following reduction.

**Every simple odd cycle traverses $m,v,M$ in order, in one of the two
orientations. Conversely every simple cycle traversing $v,M$ is odd.**

The largest active sum at $M$ is $v=a+M/a$. Indeed
$xy=a(x+y-a)+(x-a)(y-a)$, with equality precisely when $x=a$.
At the largest sum equality is necessary, so its only outgoing edge
joins $v$ to $M$, from $(a,ak)$. As a product, $v$ has the representation
$(a,k+1)$ with sum $m$. A different legal representation would have both
factors strictly greater than $a$, and the same identity would give its
sum strictly less than $v/a+a=m$. That smaller sum would be joined to
$m$ in the equal-product graph, contradicting the minimality of $m$ in
$K$. Thus $v$ has exactly two neighbours, $m$ and $M$.

Use the known proper colouring below $M$ that gives active sums in $K$
colour 1 and every product-only vertex the opposite of its representing
sums. The vertex $v$ is product-only at $M-1$, so it has colour 0.
Each other neighbour $w$ of $M$ is the sum of a different factorization
of $M$ and satisfies $2\sqrt M\le w<v$. The known bounds
$M\ge a^3$ and $a\ge32$ imply $w\ge6a+30$, so $w\in K$.
The pair $(a,w-a)$ shows that $w$ is active below $M$, since
$a(w-a)\le M-a$. Give $M$ colour 0. Exactly one edge, $vM$, then has
equal endpoint colours. It follows that a simple cycle is odd exactly
when it uses that edge. In particular, the minimum possible number of
monochromatic admissible factor pairs at $M$ is one. Recolouring $v$
moves the sole monochromatic pair from $(a,ak)$ to $(a,k+1)$.

## Distance and counting

Set $B=G-\{M,v\}$ and $W=N_G(M)\setminus\{v\}$. Shortest odd cycles
are counted up to rotation and reversal, with no designated start or
orientation. Each has a unique orientation that starts at $m$ along its
path in $B$ and returns along $w,M,v,m$. All paths in $B$ from $m$ to a
member of $W$ have even length when they exist. Thus

$$
g_{\rm odd}(G)=3+\min_{w\in W}d_B(m,w).
$$

The sum of the numbers of shortest $m$–$w$ paths over all minimizing
$w$ gives the exact number of shortest odd cycles. The algorithm measures
distance in the original graph with the two indicated vertices deleted.
It counts each step between one sum and one product as a single edge.

| $a$ | Common segment $m,v,M$ | Odd girth | Number of shortest odd cycles |
|---:|---|---:|---:|
| 32 | 82, 1600, 50176 | 27 | 36 |
| 35 | 90, 1925, 66150 | 25 | 16 |
| 37 | 97, 2220, 80771 | 27 | 13,576 |
| 53 | 132, 4187, 219102 | 31 | 3,173,640 |
| 54 | 132, 4212, 224532 | 31 | 9,035,860 |
| 64 | 153, 5696, 360448 | 35 | 6,539,322 |

For $a=53$, the nearest other neighbours of $M$ are
$1007,1537,2173,2887$, all at distance 28 from $m$ in $B$. For $a=54$,
18 of the 22 other neighbours attain distance 28. Full lists are in
[the data](critical-cycles.csv).

## Independent graph check

The first breadth-first search generates each vertex's neighbours from
its sums and divisors on demand. The independent check enumerates all
factor pairs, builds the original graph below $M$, and runs searches
between unordered pairs of neighbours of $M$. Odd residual distances
give odd cycles by adding the two edges incident with $M$. This method
computes the count without selecting $m$ or $v$ as compulsory points.
Another pass explicitly two-colours the graph with only the edge $vM$
deleted, checks that its endpoints receive equal colours and that the
remaining neighbour of $v$ is $m$. The two independent searches agree
on all 12 listed parameters through 54. The row at 64 uses the first
search. The recorded run took 28.931 seconds. Run from the experiments
directory.

~~~text
python critical_cycles.py --independent-through 54 32 33 34 35 36 37 38 39 40 45 53 54 64
~~~

## Beyond the first cutoff

A separate program enumerates the ordinary graph up to $M+a^2-1$, determines the first odd cycle by parity union–find, measures the distance $L$ in the factor-sum graph, and compares path counts in the residual bipartite graph with the parity cover of the ordinary graph. It also computes the unit cut and checks an explicit 31-cycle for $a=54$ edge by edge.

~~~text
python -B verify_critical_windows.py 32 53 54
python -B verify_critical_windows.py 37
~~~

For each of these four parameters the checks cover $M$, the step before and at the first new branch, and $M+a^2-1$. At $a=37$ the first new branch shortens the odd girth from 27 to 25 and raises the minimum monochromatic-pair count from one to two. At $a=53$ the first new terminal is isolated after its middle vertex is deleted. At $a=54$ the first new terminal supplies 2,766,280 shortest cycles avoiding the old middle vertex. [Independent program](verify_critical_windows.py) · [Exact outputs for the sixteen cutoffs](critical-window-verification.log) · [Review and two edge-disjoint cycles at 37](../reviews/critical-girth-manuscript.md)
