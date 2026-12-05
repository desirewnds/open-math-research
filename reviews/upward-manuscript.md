# Independent manuscript review of upward paths

Reviewed 2 December 2026. The unconditional bounds for $F$ and $S$, the conditional implication from Chan’s conjecture, and the two-sided distance estimate pass this mathematical review. The four table rows in the manuscript, the empty cut at $a=10^{10}$, and the 70,938-edge certificate also pass independent checks. I found no outstanding correction to the mathematical claims in the reviewed draft. This is an AI review. The manuscript identifies the portions checked in Lean and makes no priority claim.

| Reviewed file | SHA-256 |
| --- | --- |
| [Final TeX](../history/reviewed/papers/upward-paths.tex) | 755f1e6d1d7330199c7fec3401e342177fe4660194aca0d197f693b5e07761fa |
| [Final PDF](../history/reviewed/papers/upward-paths.pdf) | b5256825434c5eabb330afc5442145f2c71972738defe60fc0b8105d1d51b728 |
| [Exact component formula](../history/reviewed/papers/sum-product.tex) | cc5489241ac12d5b6d7f8b70726f46fee8406663aa36dd484f95e320af1b71a3 |
| [Companion lower bound](../history/reviewed/papers/second-order-lower-bound.tex) | 7558110d3a85ccb5d16016dc3acc411d0c1b60c295d0417f9a4fd78ff712bc8f |
| [Finite thresholds](../experiments/upward-thresholds.csv) | e31c81a9213911c3658397d68c99b7ce78b6ef4b131c8c06e77864ebae40d334 |

## Finite colouring threshold

Hindman and Phulara’s definition colours the finite interval $[1,N]$. It requires $a\le x<y$ and a common colour for the sum and product. The factor colours are unrestricted. The companion component theorem is for $a\ge32$, with $H=6a+30$ and $m=\min K_a$. Its conclusion gives the actual first forcing integer $S(a)=a^2(m-a-1)$. The present argument uses connectivity in the graph with unrestricted witnessing products. The companion theorem justifies passing back to the finite colourings. The increasing path construction puts every integer at least $F$ in $K_a$, so $m\le F$ and the correction term is exactly $a^2(m-2a-1)$. [Hindman and Phulara, definition and table scope](https://nhindman.us/research/plustimesnumberspost.pdf#page=1) · [Companion component theorem](../history/reviewed/papers/sum-product.tex)

## Unconditional estimates and sources

The rectangular edge has positive jump $v$, common product $p(p+1)t(t+v)$ and smallest factor $pt$. The condition $pv>t$ makes the inner factors distinct. In the elementary range, choosing the first suitable residue $t$ gives $pt-a<p^2$ and $t<a/p+p$. The constant $20$ leaves room for $2(pt-a)+2t<14a^{2/3}$.

In the intermediate range the odd $d=2p+1$ divides $2s+v$, where $v$ is the least nonnegative residue of $-2s$ modulo $d$. The half-open interval stays inside $(0,1)$ and gives $D/32\le pv<D/2$. Here $t=(s-pv)/d$ is integral, $0<t\le3D/256$ and $2pt=s-t-pv\ge2a$. This covers every starting residue. Subtracting the sum over even denominators gives exactly the required sum over odd ones. For both reciprocal phases the derivative is $Y/x^2$, and $Y/M^2\gg D^2/a\to\infty$ uniformly. The exponent-pair convention therefore applies. [Trudgian and Yang, §1](https://arxiv.org/pdf/2306.05599#page=1)

For $A=(a/P^2)^\kappa P^{\ell-1}$ the maximum on the intermediate range is $O(a^{(\kappa+\ell-1)/3})$. Thus $J=\lfloor A^{-1/(1+\kappa)}\rfloor$ tends to infinity uniformly. Erdős–Turán gives discrepancy $O(A^{1/(1+\kappa)})$, while $w^{1+\kappa}/A\asymp D^{2+\kappa+\ell}/a^{1+\kappa+\ell}$. A fixed sufficiently large starting constant forces a sample point on the required side. The classical pair gives $11/17$ and $45/17$ without loss. Bourgain’s Theorem 6 states the exponent pair with an arbitrary positive loss in *both* coordinates. Choosing this loss in terms of the prescribed $\varepsilon$ gives $38/59+\varepsilon$ and $156/59+\varepsilon$. [Erdős and Turán, Theorem III](https://users.renyi.hu/~p_erdos/1948-02.pdf) · [Bourgain, Theorem 6](https://arxiv.org/pdf/1408.5794#page=20)

## Chan’s hypothesis and the second proof

For $\rho<2/3$, the shifted integer $X$ lies between $a/2$ and $a$. The inequality $D/Q\ge C a^\beta$ absorbs both the floor error and $X^\beta$, giving $D/(256Q)\le r\le D/(128Q)$. With $p=2d-1$ the new inner sum is $4db-4r=4k$, the jump is $8r>0$, and $4pr>2t$ gives strict inner factors. The estimate $2pt=4k-2t-4pr\ge2a$ places all four factors above the cutoff. The new sum stays divisible by four. The first multiple of four at or above the real starting point is strictly less than that point plus four. The elementary range covers $\rho\ge2/3$ directly.

Chan’s Question 1 and Conjecture 2 apply to every sufficiently large *integer* $X$ and to fixed $0<c_1<c_2\le1$. Taking $(\alpha,c_1,c_2)=(1/2,1/2,1)$ gives the exact balanced-divisor hypothesis for each positive $\beta$. This yields the stated conditional estimate for $m$ and $S$. The alternative unconditional argument correctly uses Proposition 1 with $\beta=(\kappa+\alpha(\ell-\kappa))/(1+\kappa)+\eta$. At $\alpha=1/(2+\kappa+\ell)$ its exponent is $\theta+\eta$. Its conclusion concerns $m$ and retains the arbitrarily small loss. The all-residue result for $F$ and the loss-free classical exponent have their own proof above. [Chan, §6, Question 1, Conjecture 2 and Proposition 1](https://arxiv.org/pdf/0709.2723#page=7) · [Published chapter](https://doi.org/10.1515/9783110208504.7)

## Shortest paths and kernel coverage

For every upward edge, $a(s+j-a)\le z\le s^2/4$ bounds $j$ by $D^2/(4a)$. A descending move makes the decrease in $1/D$ negative. Telescoping along an arbitrary path ending at offset $D'\ge4a+30$ gives at least $4a(1/D-1/D')\ge3a/D$ steps for $D\le a$. Every vertex on a nontrivial path has positive offset. Overshooting the target preserves this estimate.

For the upper bound, the odd-divisor construction gives $v\ge D^2/(8192a)$. In the second range, $p=\lceil4a/D\rceil\le9a/D$ and $p^2\le D/64$ follow from $20^3>81\cdot64$. This yields $t<17D/64$, $pv>D/2$ and $v\ge D^2/(18a)$. Until first reaching the tail the offset is at most $5a$. Each chosen move decreases $1/D$ by at least $c/[a(1+5c)]$ with $c=1/8192$. The smaller sum is below $H$ even on the last move, so each witnessing product is at most $H^2/4$.

I replayed `lake env lean --trust=0 PathDistance.lean` with Lean 4.16.0, exit code zero. The source hash was `1c3b5ed06a5eba556a02862567b4e96e4865d3492ba533d50e4b1eb70e82324b`. The declaration `to_tail_lower` asserts $3a\le nD$ for any product predicate and any $n$-edge walk from $2a+D$ to $t\ge6a$, assuming $a\ge1$ and $D\le a$. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The companion `UpwardPath` source and its same-hash kernel transcript verify the integer edges and passage to finite forcing. The real-power estimates, production of analytic witnesses and upper distance comparison are covered by the written proof. [PathDistance](../lean/PathDistance.lean) · [UpwardPath kernel transcript](../lean/upward-path-kernel.log)

## Exact computations and the large certificate

The distributed threshold program completed the direct-product check for all 253 parameters $4\le a\le256$ and the difference-of-squares checks at $F-1,F$ for the 17 recorded parameters. Its complete CSV output matched the stored file. I then independently recomputed every reported large row using a fresh integer implementation.

| $a$ | $m-2a$ | $F-2a$ | $S(a)$ |
| ---: | ---: | ---: | ---: |
| $10^6$ | 5,189 | 6,556 | 1005188000000000000 |
| $10^8$ | 59,837 | 81,628 | 1000598360000000000000000 |
| $10^9$ | 193,517 | 269,109 | 1000193516000000000000000000 |
| $10^{10}$ | 690,803 | 1,037,134 | 1000069080200000000000000000000 |

For reproducibility, the independent calculation used $W=\lceil12\sqrt a\rceil$, $J=\lfloor W^2/(4a)\rfloor$. Between $W$ and an explicit tail it supplied a rectangle at each offset by scanning $p$, setting $v=(2p+1)-(2s\bmod(2p+1))$ and checking $pt\ge a$ and $pv\ne t$ for $t=(s-pv)/(2p+1)>0$. The explicit offset was $(2p_0+1)(h+p_0-1)+1-2a$, with $p_0$ the largest integer at most $(a/2)^{1/3}$ satisfying $h=\lceil a/p_0\rceil\ge p_0(2p_0+2)$. At $a=10^{10}$ this certified 10,494,197 consecutive sources individually.

Below $W$ the independent enumeration factored $2s+j=fg$ for each potential edge, using $f=2p+u$, $g=2t+v$, $j=uv\le J$ after arranging $f\le g$. Both factors are at most $2W$ since $pv+tu\le W$. It sufficed to enumerate $\lceil4a/(2W)\rceil\le f\le\sqrt{4a+2W+J}$, with $4a+2\le fg\le4a+2W+J$, and the ordered factorizations of each $j$. Matching parities recovers the positive integers $p,t$. The checks $pt\ge a$ and $pv\ne tu$ give all admissible edges. Joining every pair of endpoints and identifying offsets at least $W$ yields $m$. The last source with no outgoing edge gives $F-1$.

At $a=10^{10}$ I separately checked the cut at offset 690,802. The jump bound leaves eleven possible sizes and 66 possible source–jump combinations crossing that cut. Factoring $(w-t)(w+t)=j(2s+j)$ and testing parity, distinctness and both factor cutoffs found zero crossings.

I also streamed the certificate generator into a separately written integer checker. All 70,938 four-factor rows had admissible strict factor pairs, equal products, connected sums and positive jumps. The first sum was 20,000,690,803, the bridge was reached at move 22,682 and the last sum was 20,008,775,698. The canonical row digest was `a054e462e90dd4caf9512e2c8003d9ff251f960e5565aad90ba3b6423988b954`. The largest jump was 1,688. At the endpoint $p=1708$, $d=5\,854\,802$, $pd=10\,000\,001\,816\ge a$ and $d>p(p+1)$. The companion’s two-edge continuation increases $d$ by one at each repetition. The cut and this explicit path establish the exact $m$ independently of the large table computation. [Certificate generator](../experiments/explicit_tail_path.py) · [Archived certificate digest](../experiments/explicit-tail-path.log)

## Editorial resolution and companion chronology

The final draft corrects rounding to the first multiple of four, gives the actual title of the lower-bound companion, and describes the observed distinction between $m$ and $F$ directly. Two historical remarks in the hashed companion sources can be read in publication order. The growing lower bound answers the first manuscript’s question about $m-2a=O(\sqrt a)$ negatively, and this third manuscript improves the second manuscript’s $8/3$ upper endpoint. Neither affects the quoted companion theorems. An explanatory note for readers of all three documents suffices.
