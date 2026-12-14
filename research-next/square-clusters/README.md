# Square centres and clustered equal-product crossings

Research manuscript by **Open Mathematics Research project**, 3 December 2026, on the local branch `research/sharp-distance`. For a moving sum boundary, two nearly simultaneous equal-product witnesses with nearly equal denominators have a common primitive integer direction. Counting these directions gives matching upper and lower bounds, with a different logarithmic factor when the denominator range is narrowed. [Manuscript](square-clusters.pdf) · [Main source](square-clusters.tex) · [Reproduction transcript](checks.txt)

## Which objects are counted

The subsequent paper extends the direction estimate to its sharp width exponent and gives the complete degree tails, including a matching family of witnesses separated from the minimum. [Minimizing factors and the spacing of equal-product crossings](../record-spacing/README.md)

Fix a nonsquare integer $b\ge2$ and an integer $c\ge0$. At a positive integer $a$, put $H(a)=(b+1)a+c$ and $R(a)=2\sqrt{a(ba+c)}$. A witness is one numerical pair $(P,s)$ for which there exist integers $a\le x<y$, $a\le U<V$ with $P=xy=UV$ and $s=x+y<H(a)\le U+V$. Define $B(a)$ as the least eligible $s$, with an empty minimum equal to infinity, and $\Delta(a)=B(a)-R(a)$. For the original target $6a+30$, such a witness supplies one edge into a sufficient connected tail of the colouring graph. [Connection to the colouring problem](../linear-tail/README.md)

Let $D(P)$ be the greatest integer parameter admitting an outside pair for $P$. At $D=D(P)$, choose the smallest eligible outside factor $U$ and let $d$ be the smaller reduced denominator of $x/U$ and $y/U$. Theorem 6 counts **ordered pairs of witnesses** eligible at their respective endpoints in $[X,2X)$. A physical witness enters once regardless of its number of factorizations. Different ordered pairs can have the same two endpoints. Both terminal gaps are at most $W$, and the separations satisfy

$$
0<\lvert D-D'\rvert\le KW,\qquad 0<\lvert d-d'\rvert\le Kd\sqrt{W/X}.
$$

For a suitable fixed $K=K(b,c)$ and each fixed $C_0>0$, the following estimates hold uniformly as $X\to\infty$. All logarithms are natural. [Theorem 6 and proof](matching-pairs.tex)

| Range of both denominators | Width | Number of ordered pairs up to positive constant factors |
| --- | --- | --- |
| $[X^{1/4},\sqrt X]$ | $(\log X)^4\le W\le C_0X^{1/5}$ | $W^3\log^2(2W)$ |
| $[\sqrt X/2,\sqrt X]$ | Same | $W^3\log(2W)$ |
| $[P_0,2P_0]$, $0<P_0\le\sqrt X/2$ | $1\le W\le C_0X^{1/5}$ and $Y=WP_0^2/X\ge(\log X)^4$ | $W^3\log(2Y)$ |

For a general band the upper bound $O(W^3\log(2+Y))$ also holds below the stated matching range. Integer spacing forces the count to vanish when $2K\sqrt Y<1$. In the factorization $U=pM,\ V=qN$, the changes in $(p,M)$ and $(q,N)$ have an integral determinant of absolute value $o(1)$ when both coordinates change. The two changes therefore lie along one primitive direction $(m,-n)$. A direction contributes at most order $W^3/(mn)$. Near suitable pairs of squares a grid of actual terminal factorizations realizes this order for many directions. In the top band $m$ and $n$ have comparable size, which removes one logarithm. [Upper count](nearby-divisors.tex) · [Matching construction](matching-pairs.tex)

## Theorem register

Here $h=X^{1/5}(\log X)^{-2/5}$, and probabilities referring to a site use the uniform integers in $[X,2X)$. Each item has a written proof in this research version.

| Result | Content and proof dependencies |
| --- | --- |
| Theorem 1 | If $W\to\infty$, $W=o(\sqrt X)$, $E\to\infty$ and $E\le\epsilon W$, at least order $E$ disjoint intervals of length comparable to $W$ each share at least order $W$ witnesses. Throughout each interval $\Delta\ll\sqrt W+E^2/W$. If $W\ge(\log X)^2$, a positive fraction can be chosen with both denominators at least $\kappa_b\sqrt X$ at every eligible outside pair. The proof uses a bounded-cell count near $S^2-bT^2=c$, an exact product identity and congruence estimates. [Sections 1–2](square-clusters.tex) · [Lattice background](../rare-crossings/rare-crossings.tex) |
| Corollary 2 | At $W=h$ all witness-count moments of order $q>3$ diverge, even restricting the expectation to a specified set with $\Delta/h\to0$ uniformly. For the band $d\ge\kappa_b\sqrt X$ the third factorial moment divided by the cube of its mean is at least order $\log X$. Uses Theorem 1, a sector bound for the band and the physical first moment for the full-range comparison. [Section 3](square-clusters.tex) · [First moment, Theorem 2](../crossing-layers/crossing-layers.tex) |
| Theorem 3 | Write $J_n(a)$ for the number of strict increases of $B$ across edges starting in $[a,a+n)$. For $1\le n\le h$ and integer $K\ge1$, $\Pr(J_n\ge K)\ll(n/(hK))^{5/8}$. At least order $h^{7/4}$ starting sites satisfy $J_{\lfloor h\rfloor}\gg\sqrt h$. The upper bound uses the single-site gap tail and a count of terminal labels. The lower bound uses Theorem 1 and the positive slope of $R$. [Section 3](square-clusters.tex) · [Gap tail](../crossing-scale/crossing-scale.tex) · [Terminal labels](../witness-lifetimes/witness-lifetimes.tex) |
| Theorem 4 | For $1\le W\le CX^{1/5}$, oriented terminal certificates with $X^{1/4}\le p\le C\sqrt X$ admitting a nearby divisor comparison satisfy an $O(W^3\log(2W))$ incidence bound. For $p\ge\lambda\sqrt X$ the bound is $O_\lambda(W^3)$. The comparison may be made on either side. The proof counts centres and multiplier choices separately in each primitive direction. [Precise inequalities and proof](nearby-divisors.tex) |
| Corollary 5 | Under Theorem 4's hypotheses and the two proximity inequalities with equality of coordinates allowed, the number of ordered pairs of distinct oriented terminal certificates is $O(W^3\log^2(2W))$. With $p\ge\lambda\sqrt X$ it is $O_\lambda(W^3\log(2W))$. The shell estimates in Theorem 4 and the vanishing determinant also bound the number of distinct genuine jumps admitting such a neighbour. [Section 4](nearby-divisors.tex) |
| Theorem 6 | The three physical-witness counts above use Corollary 5 for their upper bounds. The lower construction counts primitive centres and coprime divisor progressions, uses the outside-pair coefficient comparison from Theorem 1 to identify the last eligible factorization, and excludes equal endpoints and equal canonical denominators. [Section 5](matching-pairs.tex) |

A finite example illustrates the difference between the first and third results. For $b=5,c=30$, $T=64079$, $S=143285$ and $W=1024$, the 69 integers $a=T^2-u$ with $68\le u\le136$ share 144 distinct witnesses in the width-$W$ window. Direct graph enumeration finds 14 increases between consecutive sites in that interval. The all-denominator count of strict jumps on $[X,2X)$ and the optimal remainder for the colouring threshold remain open. The earlier sufficient higher-moment route to the jump count is still available for $5/2<q\le3$. A separate companion proves a limiting law for the cause of expiry of a uniformly sampled small-gap jump at $b=5,c=30$. [Finite rows](checks.txt) · [Earlier sufficient condition](../crossing-process/short-records.tex) · [Companion proof and sampling rule](../crossing-process/terminal-causes.md)

## Reproduction and review

From this directory run the following with Python assertions enabled. The programs use the standard library and the existing graph enumerator in this repository. Lean 4.16.0 supplies the only Lean dependency, `Std`. The pinned PDF build uses Tectonic 0.17.0+20260731, bundle v33 and `SOURCE_DATE_EPOCH=1796256000`. A first build needs the TeX resources in the local cache. An offline rebuild needs only the three TeX sources from this folder and that cache. [Versions, commands, output and hashes](checks.txt)

~~~sh
python -B -X utf8 check_square_clusters.py
python -B -X utf8 check_directions.py
python -B -X utf8 check_rational_centres.py
lean --trust=0 SquareClusters.lean
SOURCE_DATE_EPOCH=1796256000 tectonic --only-cached --keep-logs square-clusters.tex
~~~

The square-grid program compares 189 minima with a separate integer graph search. The signed-chord program checks product and determinant identities on three finite blocks and distinguishes the finite cases in which the determinant forces parallel chords. The rational-centre program enumerates all eligible outside divisors at the physical endpoint and one step beyond for five test directions. Lean checks the grid excess, existence of a strictly ordered crossing under the stated floor and cap hypotheses, the signed product change, the norm identity and the integer determinant identity. Every printed declaration uses exactly `propext` and `Quot.sound`. The asymptotic counts and limiting probabilities have analytic proofs. [Lean declarations](SquareClusters.lean) · [Square grids](check_square_clusters.py) · [Divisor chords](check_directions.py) · [Primitive centres](check_rational_centres.py)

Independent AI derivations and reviews checked multiplicity under reflection, the sign of the rounded grid factors, integer parallelism, uniqueness of the terminal outside factor, removal of equal endpoints, and uniformity as the denominator band moves. The maintainer set the research objective. AI developed the proofs, calculations and manuscript. Human peer review and academic priority remain open.

The literature check on 3 December 2026 covered the original two-colour problem and nearby factorizations of integers. Chan's four-factor parametrization is an antecedent of the rectangular grid, and his later manuscript studies several factorizations of one integer. The initial research lead was OpenAI mathematics family 164 in the fixed catalogue. The arithmetic estimates used here are derived in the linked local manuscripts. [Hindman–Phulara](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Chan, §2](https://arxiv.org/abs/math/0503438) · [Chan, three factorizations](https://arxiv.org/abs/2507.07094) · [OpenAI catalogue revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)
