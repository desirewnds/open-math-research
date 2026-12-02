# When raising the least factor preserves every component

English edition of the [reviewed Chinese proof](../../problems/parameter-plateaux.md). Use one common vertex set, the positive integers, with isolated vertices where necessary. Two different sums are adjacent in $E_a$ if two pairs of distinct integers, each at least $a$, have those sums and the same product. Write $m(a)$ for the least vertex of the component containing all sufficiently large sums. Since $E_{a+1}\subseteq E_a$, $m(a)$ is nondecreasing. Let $F(a)$ be the start of the interval where every sum has a strictly upward edge.

<a id="transition"></a>

## Which witnesses disappear?

Every lost witness has $a$ as its least outer factor. The equal-product rectangle representation puts its pairs in the form
$$
(pt,(p+u)(t+v)),\qquad ((p+u)t,p(t+v)),\qquad pt=a,\quad p,t,u,v\ge1,\quad ut\ne pv.
$$
The smaller sum is $s=2a+pv+tu$, the larger $s+uv$. The smallest possible lower endpoint is $2a+B(a)$, where $B(a)$ is the minimum over $pt=a$ of $p+t$ if $p\ne t$ and $3p$ if $p=t$. In the first case take $u=v=1$. In the second, strict factors require $u\ne v$, and $(u,v)=(1,2)$ suffices. The edge itself may retain another witness. [Rectangle proof](../../papers/second-order-lower-bound.tex#L96)

The partitions into connected components coincide exactly when every lost witness with $s<F(a+1)$ joins two vertices still connected in $E_{a+1}$. For larger $s$, both ends are already in its tail component. The remaining list is finite since the common product is at most $s^2/4$. Connectivity can also be tested finitely by identifying the connected tail to one vertex. In particular $2a+B(a)\ge F(a+1)$ suffices for a plateau.

<a id="density"></a>

## A lower density for full partition stability

Put $\theta_0=38/59$. The upward-path theorem gives $F(a+1)-2a<a^\theta$ eventually for every $\theta>\theta_0$. Suppose no divisor of $a$ lies in $[a^{1-\theta},a^\theta]$. In each split $pt=a$ one side then exceeds $a^\theta$. Thus $B(a)>a^\theta$ and the partition survives. [Uniform upper bound and quantifiers](../../papers/upward-paths.tex#L56)

For $5/8<\theta<2/3$, absence of such a divisor is equivalent to one of two disjoint conditions. Either a prime factor exceeds $a^\theta$, or three specified prime factors, with multiplicity, have every pairwise product greater than $a^\theta$. Further smaller factors are allowed. To prove the classification, normalize the logarithms of all prime factors to sum to 1. Put $\alpha=1-\theta$ and $w=2\theta-1>1/4$. Outside the first case all weights must be below $\alpha$. At most three exceed $w$. With zero, one or two such weights, keep one if present, discard at most one and add the small weights one by one. The final total exceeds $\theta$ since the discarded weight is below $\alpha$. A step of at most $w$ cannot jump across $[\alpha,\theta]$. With three large weights, start at any one and add all small weights. The sum must stay below $\alpha$, so the other two have sum greater than $\theta$. Conversely either prime-factor condition forces one side of any factorization above $a^\theta$. In a qualifying triple with ordered weights $t\le u\le v$, the inequalities $t+u,t+v>\theta$ and $t+u+v\le1$ imply $t>w$. This also proves uniqueness.

The no-balanced-divisor set has natural density
$$
 C(\theta)=\log(1/\theta)+
 \int_{2\theta-1}^{1/3}\frac{dt}{t}
 \int_{\max(t,\theta-t)}^{(1-t)/2}
 \log\!\frac{1-t-u}{u}\,\frac{du}{u}.
$$
On $X<n\le2X$, count multiples of the unique large prime in the first case; Mertens’ reciprocal-prime formula gives the first term. For the second case order the primes, write their logarithms in units of $\log X$, and integrate $dt\,du\,dv/(tuv)$ over $t\le u\le v$, $t+u>\theta$, $t+u+v\le1$. Mertens’ formula gives convergence on every box separated from zero. Repeated large primes occur in $o(X)$ integers by summing $1/p^2$. For $pqr\le X^{1-\eta}$ the total rounding error in counting multiples is $O(X^{1-\eta}(1+\log X)^2)=o(X)$ for fixed $\eta>0$. The remaining boundary layer has weight tending to zero with $\eta$; each triple contributes $O(X/(pqr))$ since $pqr\le2X$. All coordinates are bounded away from zero, and replacing $\log n$ by $\log X$ affects only a vanishing boundary layer. Dyadic summation gives the natural density. [Original analytic inputs](../../sources/critical-obstruction.md)

Let $\theta$ decrease to $\theta_0$. Continuity gives lower natural density at least $C(\theta_0)$ for the **full partition plateau**. For a strict rational bound put $b=1-3\theta_0/2=2/59$ and $x=21/97$. At total weight $\sigma=t+u+v$, the area in the $(t,u)$ plane is $(2\sigma-3\theta_0)^2/12$ for $3\theta_0/2\le\sigma\le1$. This follows by taking the ordered sixth of the simplex in the nonnegative coordinates $\sigma-\theta_0-t,\sigma-\theta_0-u,\sigma-\theta_0-v$. Its integrand is at least $27/\sigma^3\ge27[1+3(1-\sigma)]$. Integration bounds the triple term below by $3b^3+9b^4/4$. Truncating the positive series for $\log(59/38)$ gives
$$
 C(\theta_0)>2\sum_{j=0}^3\frac{x^{2j+1}}{2j+1}+3b^3+\frac94b^4
 >\frac{44007}{100000}.
$$
The value from numerical integration is approximately $0.44007144868$. Existence of a natural density for the full plateau set remains open. [Independent rational check](../../reviews/parameter-plateaux.md) · [Exact arithmetic](../../experiments/parameter_plateaux.py)

<a id="blocks"></a>

## Four consecutive parameters and jumps

Choose $\theta_0<\theta<\gamma<e^{-1/3}$. Tao and Teräväinen’s Theorem 1.12 gives positive lower natural density of $n$ for which each of $n+1,n+2,n+3$ has a prime factor exceeding $n^\gamma$. For large $n$, $n^\gamma>(n+i)^\theta$ for $1\le i\le3$. Applying the first prime-factor condition to each of these three integers proves that four consecutive graphs have the same partition. Hence $m(n+1)=m(n+2)=m(n+3)=m(n+4)$. [Original theorem and its strict exponent](https://arxiv.org/pdf/1904.05096#page=10)

Write $\Delta m(a)=m(a+1)-m(a)$. In each large dyadic interval $(X,2X]$, the sum of the increments is $2X+o(X)$ by telescoping, since $m(a)=2a+o(a)$. The block density just proved yields at least $(C(\theta)-o(1))X$ zero increments for each fixed $\theta>\theta_0$ sufficiently close to $\theta_0$. Subtract three times the number of positive increments and take $\theta\downarrow\theta_0$. The lower limit of $X^{-1}\sum(\Delta m(a)-3)_+$ is at least $3C(\theta_0)-1>0.32$. Each increment is $O_\varepsilon(X^{38/59+\varepsilon})$, so every sufficiently large such block contains $\gg_\varepsilon X^{21/59-\varepsilon}$ parameters with $\Delta m(a)\ge4$. Unbounded jumps and arbitrarily long plateaux remain open. The written arguments have independent AI review; the density statements have no Lean formalization. [Reviewed proof](../../reviews/parameter-plateaux.md) · [Finite checks](../../experiments/parameter-plateaux.log)
