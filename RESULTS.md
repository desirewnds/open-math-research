# Theorem register

Each identifier denotes a statement with the hypotheses below. All entries belong to the candidate `0.1.0-rc.1`. A future change in mathematical meaning requires a new identifier or a versioned erratum. The mathematical sources are fixed by Git tag `v0.1.0-rc.1`. [Notation and open questions](topics/sum-product/README.md) · [Verification matrix](verification/COVERAGE.md) · [Papers](papers/README.md)

In the growth estimates, $\delta=1-(1+\ln\ln2)/\ln2$ and $\gamma=\ln(1/\ln2)/\ln2$. All unmarked logarithms are natural.

For the threshold graph write $H=6a+30$, $K_a$ for the component containing the tail, $m=\min K_a$, $D=m-2a$, $M=S(a)$, $k=m-a-1$ and $v=a(k+1)$. The balanced-product estimate uses its own interval length $H$.

<a id="sp-tail"></a>

## SP-TAIL · The connected tail

For $a\ge32$, every sum at least $H=6a+30$ is in one connected component of the unrestricted equal-product graph.

[Lemma 2](papers/sum-product.tex#L100) · [AI review](reviews/manuscript-referee.md) · [component-values.csv](experiments/component-values.csv)

**L4.** Full integer statement. [SumProduct.Component.tail_in_K](lean/ComponentThreshold.lean#L291)

Proof inputs. Bounded shifts in Lemma 1 connect the tail with steps of lengths 3 and 5.

Attribution. Project construction extending equal-product moves used by Hindman and Phulara.

<a id="sp-exact"></a>

## SP-EXACT · A component determines the first forced match

For $a\ge32$ and $m=\min K_a$, $S(a)=a^2(m-a-1)$. The threshold quantifies over arbitrary colourings of $[1,N]$ with strict factors $a\le x<y$.

[Theorem 3](papers/sum-product.tex#L121) · [AI review](reviews/manuscript-referee.md) · [component-values.csv](experiments/component-values.csv)

**L4.** Full finite-colouring equivalence, including both sides of the cutoff. [SumProduct.Component.first_exists](lean/ComponentThreshold.lean#L382) [SumProduct.Component.exact_threshold](lean/ComponentThreshold.lean#L434)

Proof inputs. The proof also bounds the products along the forcing path and constructs a colouring below the candidate.

Attribution. Project formula. The original finite problem is due to Hindman and Phulara.

Dependencies in this register: [SP-TAIL](#sp-tail).

<a id="sp-small"></a>

## SP-SMALL · Endpoints through 31 and the two table corrections

All $1\le a\le31$ have the exact endpoints in the table of §5 (in particular $S(1)=8,S(2)=24$). The corrected endpoints are $S(53)=219102$ and $S(54)=224532$.

[§5, endpoint table and its two corrections](papers/sum-product.tex#L244) · [AI review](reviews/manuscript-referee.md) · [certificates.json](experiments/certificates.json) · [verify_certificates.py](experiments/verify_certificates.py)

**L4.** Full stated endpoints. Additional Python certificates at 32 and 106 have no separate concrete Lean endpoint declaration. [FiniteCorrections.small_exact](lean/SmallThresholds.lean#L165) [FiniteCorrections.interval53](lean/FiniteCorrections.lean#L278) [FiniteCorrections.interval54](lean/FiniteCorrections.lean#L281)

Proof inputs. Direct finite two-colour tests on both sides of each proposed cutoff are independent of the component formula.

Attribution. The first 31 entries reproduce the authors’ table. The two corrections are project findings.

<a id="sp-div"></a>

## SP-DIV · Square divisibility

$a^2\mid S(a)$ for every positive integer $a$.

[Corollary 4](papers/sum-product.tex#L197) · [AI review](reviews/manuscript-referee.md) · [certificates.json](experiments/certificates.json)

**L4.** Full universal statement. [ResearchResults.square_divides_first_threshold](lean/ResearchResults.lean#L36)

Proof inputs. Use the exact formula for large parameters and the independently checked table for the small ones.

Attribution. The original conjecture 3.4 asks for divisibility by $a$. The original table also suggested square divisibility.

Dependencies in this register: [SP-EXACT](#sp-exact) · [SP-SMALL](#sp-small).

<a id="sp-cubic"></a>

## SP-CUBIC · A cubic bound and the leading term

$S(a)\le2a^3$ for all $a\ge3$, and $S(a)/a^3\to1$ as $a\to\infty$.

[Corollary 4](papers/sum-product.tex#L197) · [AI review](reviews/manuscript-referee.md) · [component-values.csv](experiments/component-values.csv)

**L4.** Absolute bound and an integer-quantifier formulation equivalent to the limit. [ResearchResults.first_threshold_le_twice_cube](lean/ResearchResults.lean#L43) [SumProduct.Component.eventual_ratio_bounds](lean/Growth.lean#L84)

Proof inputs. The all-parameter cubic inequality uses the p=1 construction and small endpoints. The limit uses an explicit error of order strictly below the leading cubic term.

Attribution. The cubic upper bound answers a question in the original paper.

Dependencies in this register: [SP-EXACT](#sp-exact) · [SP-SMALL](#sp-small) · [SP-INTEGER](#sp-integer).

<a id="sp-integer"></a>

## SP-INTEGER · Explicit lower and upper bounds

For $a\ge32$ and $p=\lfloor(a/2)^{1/3}\rfloor$, $a^2(a+\lfloor2\sqrt a\rfloor)\le S(a)\le a^3+a^2(3p^2+8p+4)$.

[Corollary 4](papers/sum-product.tex#L197) · [AI review](reviews/manuscript-referee.md) · [component-values.csv](experiments/component-values.csv)

**L4.** Integer inequalities and the power band defining $p$; real-power rewriting is written. [SumProduct.SecondaryLower.first_forcing_lower](lean/SecondaryLower.lean#L87) [SumProduct.Component.secondary_upper_exists](lean/SecondaryUpper.lean#L83)

Proof inputs. The initial isolated sums and a chain with q=p+1 are the two inputs.

Attribution. The lower bound is Hindman–Phulara Theorem 3.1. The upper construction is project work.

Dependencies in this register: [SP-EXACT](#sp-exact).

<a id="sp-cut"></a>

## SP-CUT · A cut without crossings gives an avoiding colouring

For $a\ge2$ and $a\le L<a(a+1)$, if no equal-product edge crosses the cut after $L$, then $S(a)\ge a^2(L-a)$.

[Lemma 3](papers/second-order-lower-bound.tex#L73) · [AI review](reviews/second-order-manuscript.md) · [layer-cuts.csv](experiments/layer-cuts.csv) · [verify_layer_cuts.py](experiments/verify_layer_cuts.py)

**L4.** Finite colouring consequence; restricted divisor distributions enter later. [SumProduct.LayerBarrier.forcing_lower_of_empty_cut](lean/LayerBarrier.lean#L27)

Proof inputs. The direct cut colouring uses the factorization inequality and the uncrossed-cut hypothesis.

Attribution. Project cut-colouring construction.

<a id="sp-joint"></a>

## SP-JOINT · Distinct balanced products in a short interval

Fix $B>0$ and $C\ge2$. Let $X\to\infty$, $1\le T\le(\log X)^B$, $C^{-1}X\le W\le CX$ and $C^{-1}T\sqrt X\le H\le CT\sqrt X$. The number of distinct integers $n\in(W,W+H]$ with a factorization $n=de$ in positive integers satisfying $C^{-1}\sqrt X/T\le d,e\le CT\sqrt X$ is $\ll_{B,C} H(1+\log T)^\gamma/(\log X)^\delta$. Here $H$ is an interval length.

[Theorem 6 (input file, §5 of the main paper)](papers/short-interval-moment.tex#L139) · [AI review](reviews/joint-factor-moment.md)

**L3.** No formalization of the analytic estimate.

Proof inputs. Lemma 5 in the same paper, the two prime-factor tails and Shiu’s short-interval theorem. Constants in the size bounds are precisely those in Lemma 5.

Attribution. Project joint estimate using published mean-value bounds.

<a id="sp-lower"></a>

## SP-LOWER · An excess growing past the square-root scale

Let $E(a)=(S(a)-a^3)/a^{5/2}$. Along all integers $E(a)\to\infty$. For all sufficiently large $a$, $E(a)\gg(\log a)^{\delta/2}/(\log\log a)^{\gamma/2}$. The qualitative divergence also has an elementary proof.

[Theorem 1](papers/second-order-lower-bound.tex#L44) · [AI review](reviews/second-order-manuscript.md) · [layer-cuts.csv](experiments/layer-cuts.csv)

**L3.** Cut colouring and finite injection only; distributional estimates and limits are written. [SumProduct.LayerBarrier.forcing_lower_of_empty_cut](lean/LayerBarrier.lean#L27) [SumProduct.WindowBarrier.many_products](lean/WindowBarrier.lean#L62)

Proof inputs. The qualitative proof counts multiplication-table values. The stronger all-parameter bound uses Theorem 6 and the separated-cut injection.

Attribution. Project application to the finite threshold.

Dependencies in this register: [SP-CUT](#sp-cut) · [SP-JOINT](#sp-joint).

<a id="sp-density"></a>

## SP-DENSITY · A stronger bound in natural density

For each real $b<3/4-\delta/2$, $E(a)/[(\log a)^{\delta/2}(\log\log a)^b]\to\infty$ in natural density.

[Theorem 2](papers/second-order-lower-bound.tex#L52) · [AI review](reviews/second-order-manuscript.md)

**L3.** Finite combinatorial reduction only. [SumProduct.WindowBarrier.many_products](lean/WindowBarrier.lean#L62)

Proof inputs. The dyadic exceptional-set count uses the cut bound, the product rectangle and Ford Theorem 1(v).

Attribution. Project threshold application of Ford’s divisor estimate.

Dependencies in this register: [SP-CUT](#sp-cut).

<a id="sp-up"></a>

## SP-UP · Unconditional upper bounds from short divisors

For each fixed $\varepsilon>0$ and all sufficiently large $a$, $F(a)-2a\ll_\varepsilon a^{38/59+\varepsilon}$ and $S(a)-a^3\ll_\varepsilon a^{156/59+\varepsilon}$. The classical exponent pair gives $O(a^{11/17})$ and $O(a^{45/17})$ respectively with no $\varepsilon$ loss.

[Theorem 1](papers/upward-paths.tex#L56) · [AI review](reviews/upward-manuscript.md) · [upward-thresholds.csv](experiments/upward-thresholds.csv)

**L3.** Arithmetic of the move and transfer to the cutoff; short-divisor existence is written. [SumProduct.UpwardPath.upward_edge](lean/UpwardPath.lean#L26) [SumProduct.UpwardPath.forcing_upper](lean/UpwardPath.lean#L94)

Proof inputs. Paper Lemmas 2–4 give the local step and its analytic existence via Erdős–Turán and an exponent pair.

Attribution. Project construction using Chan’s method, Erdős–Turán and Bourgain.

Dependencies in this register: [SP-EXACT](#sp-exact).

<a id="sp-chan"></a>

## SP-CHAN · Conditional transfer from Chan’s conjecture

Assume that for every $\beta>0$ each sufficiently large $X$ admits an integer in $[X-X^\beta,X]$ with a divisor in $[X^{1/2}/2,X^{1/2}]$. Then $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$ for every $\varepsilon>0$. The more general exponent transfer is Theorem 5 (label transfer) in the same paper.

[Corollary 6 and Theorem 5](papers/upward-paths.tex#L232) · [AI review](reviews/upward-manuscript.md)

**L3.** Integer factor swap only; the conditional implication is a written theorem. [SumProduct.UpwardPath.quadruple_edge](lean/UpwardPath.lean#L104)

Proof inputs. Theorem 5 constructs steps on multiples of four, using broad-offset Lemma 2. Chan’s indicated conjecture is an additional hypothesis.

Attribution. Project implication from an explicitly unproved arithmetic hypothesis.

Dependencies in this register: [SP-EXACT](#sp-exact).

<a id="sp-distance"></a>

## SP-DISTANCE · The length of the ascent to the tail

For every fixed $\varepsilon>0$, some $C_\varepsilon$ gives $L_a(2a+D)\asymp a/D$ whenever $C_\varepsilon a^{38/59+\varepsilon}\le D\le a$ and $a$ is sufficiently large. In the lower-bound kernel, any $n$-step walk from $2a+D$ to $t\ge6a$ has $3a\le nD$ for $a\ge1,D\le a$.

[Corollary 7](papers/upward-paths.tex#L252) · [AI review](reviews/upward-manuscript.md) · [upward-thresholds.csv](experiments/upward-thresholds.csv)

**L3.** Integer lower bound in full; the two-sided asymptotic uses written analysis. [SumProduct.PathDistance.to_tail_lower](lean/PathDistance.lean#L77)

Proof inputs. The lower estimate telescopes reciprocal offsets. The upper estimate uses the quantitative step-size bounds in Lemmas 2–4. A bound on the location of the tail alone would not bound distance.

Attribution. Project distance estimate.

<a id="sp-large"></a>

## SP-LARGE · An explicit cutoff at ten billion

For $a=10^{10}$, $S(a)=a^3+690802a^2$. An empty cut supplies one side and a path of 70,938 verified four-factor steps reaches an explicit infinite progression.

[§6, exact computation](papers/upward-paths.tex#L287) · [AI review](reviews/upward-manuscript.md) · [explicit-tail-path.log](experiments/explicit-tail-path.log) · [explicit_tail_path.py](experiments/explicit_tail_path.py) · [layer-cuts.csv](experiments/layer-cuts.csv)

**L3.** No separate Lean declaration for this concrete endpoint.

Proof inputs. The exact value uses both an empty-cut lower certificate and an explicit increasing path into an infinite progression.

Attribution. Project finite calculation and mathematical certificates.

Dependencies in this register: [SP-EXACT](#sp-exact) · [SP-CUT](#sp-cut).

<a id="sp-segment"></a>

## SP-SEGMENT · The forced two-edge segment

Put $M=S(a)$, $D=m-2a$, $k=m-a-1$ and $v=a(k+1)$ for $a\ge32$. Whenever $M\le N<M+a\min(a,D-1)$ a simple cycle is odd exactly when it traverses $m,v,M$ consecutively in either direction.

[Theorem 1, common segment](papers/critical-odd-cycles.tex#L62) · [AI review](reviews/critical-girth-manuscript.md) · [critical-cycles.csv](experiments/critical-cycles.csv)

**L3.** Canonical conflict and degree-two neighbour claims are formal; the cycle classification is written. [SumProduct.CriticalCore.unique_monochromatic_edge](lean/CriticalCore.lean#L138) [SumProduct.CriticalCore.critical_neighbours](lean/CriticalCore.lean#L126)

Proof inputs. Specialize the full first-window branch classification to its single active index.

Attribution. Project statement about all ordinary odd cycles.

Dependencies in this register: [SP-WINDOW](#sp-window).

<a id="sp-window"></a>

## SP-WINDOW · All odd cycles in the first full window

For $a\ge32$ and $M\le N<M+a^2$, set $P_i=v+i(D-i)$ and $R_i=a(P_i-a)$ for integers $0\le i<D/2$ with $R_i\le N$. Deleting all such $P_i$ gives a bipartite graph. Its simple paths from $m$ to $R_i$, over these $i$, are in bijection with odd cycles up to reversal and rotation.

[Lemma 2 and Corollary 3](papers/critical-odd-cycles.tex#L123) · [AI review](reviews/critical-girth-manuscript.md) · [critical-window-verification.log](experiments/critical-window-verification.log)

**L3.** Full conflict and neighbour criteria are formal; the path bijection is written. [SumProduct.CriticalCore.first_band_iff](lean/CriticalCore.lean#L72) [SumProduct.CriticalCore.first_band_neighbours](lean/CriticalCore.lean#L215)

Proof inputs. Two minimum-product inequalities and minimality of m classify the canonical monochromatic edges. Their middle vertices have degree two.

Attribution. Project finite-window classification.

Dependencies in this register: [SP-EXACT](#sp-exact).

<a id="sp-pack"></a>

## SP-PACK · Least forced matches and edge-disjoint odd cycles

In the same full window, the least number of same-coloured sum–product pairs equals the maximum number of pairwise edge-disjoint odd cycles. Both equal a unit-capacity minimum cut.

[§2, paragraph following Corollary 3](papers/critical-odd-cycles.tex#L144) · [AI review](reviews/critical-girth-manuscript.md) · [critical-window-verification.log](experiments/critical-window-verification.log)

**L3.** Written cut reduction and integral flow argument.

Proof inputs. Apply integral max-flow/min-cut with unit capacities to the residual bipartite graph and its terminals.

Attribution. Project application of the Ford–Fulkerson theorem.

Dependencies in this register: [SP-WINDOW](#sp-window).

<a id="sp-odd"></a>

## SP-ODD · Length of the shortest odd cycle

Uniformly for $M\le N<M+a^2$, $\operatorname{og}(\Gamma_{a,N})=2L_a(m)+2\log_2\ln a+O(1)$ as $a\to\infty$, with an absolute additive bound. At $N=M$ it lies between orders $a^{21/59-\varepsilon}$ and $a^{38/59+\varepsilon}$ for each fixed $\varepsilon>0$.

[Theorem 1, equation (2); power bounds in §5](papers/critical-odd-cycles.tex#L69) · [AI review](reviews/critical-girth-manuscript.md) · [critical-cycles.csv](experiments/critical-cycles.csv) · [verify_critical_windows.py](experiments/verify_critical_windows.py)

**L3.** Lower-bound projection and integer scale estimates; the reverse construction and real asymptotics are written. [SumProduct.GirthProjection.project](lean/GirthProjection.lean#L44) [SumProduct.GirthProjection.iterated_scale](lean/GirthProjection.lean#L95) [SumProduct.GirthProjection.two_ranges](lean/GirthProjection.lean#L136)

Proof inputs. The additive law uses the branch bijection, the factor bounds from the component proof and compression/gluing Lemmas 4–5. The separate power corollaries also use the upward and distance estimates.

Attribution. Project finite-graph girth law.

Dependencies in this register: [SP-WINDOW](#sp-window) · [SP-DISTANCE](#sp-distance) · [SP-UP](#sp-up).

<a id="sp-window37"></a>

## SP-WINDOW37 · A change at two consecutive endpoints

For $a=37$ increasing $N$ from 81584 to 81585 changes the odd girth from 27 to 25 and the minimum forced-pair count from one to two.

[§5, adjacent-endpoint example](papers/critical-odd-cycles.tex#L305) · [AI review](reviews/critical-girth-manuscript.md) · [critical-window-verification.log](experiments/critical-window-verification.log) · [verify_critical_windows.py](experiments/verify_critical_windows.py)

**L3.** Independent finite computation and explicit witnesses; no Lean shortest-cycle result.

Proof inputs. Enumerate the finite graph and count by parity and by residual paths. Two explicit edge-disjoint cycles and a cut certify the number of forced pairs.

Attribution. Project finite example; disjoint cycles are given in the review.

Dependencies in this register: [SP-WINDOW](#sp-window) · [SP-PACK](#sp-pack).

<a id="sp-transition"></a>

## SP-TRANSITION · Which changes affect the partition?

On a common positive-integer vertex set the partitions for $a,a+1$ agree iff every lost witness with lower endpoint $s<F(a+1)$ already has its ends connected at $a+1$. The minimum lost endpoint is $2a+B(a)$ with $B$ given by the exact divisor formula in the proof.

[Transition criterion (unnumbered note, §1)](topics/sum-product/plateaux.md#transition) · [AI review](reviews/parameter-plateaux.md) · [parameter_plateaux.py](experiments/parameter_plateaux.py)

**L3.** Written argument on deleting equal-product witnesses.

Proof inputs. Use the equal-product rectangle in the lower-bound paper and connectivity above F(a+1).

Attribution. Project witness criterion.

Dependencies in this register: [SP-TAIL](#sp-tail).

<a id="sp-plateau"></a>

## SP-PLATEAU · A lower density for equal partitions

The set of parameters at which the entire component partition agrees for $a$ and $a+1$ has lower natural density at least $C(38/59)>0.44007$. For each fixed exponent strictly above and sufficiently close to $38/59$, the no-balanced-divisor condition is eventually sufficient. Its density tends to $C(38/59)$ from this side.

[Density bound (unnumbered note, §2)](topics/sum-product/plateaux.md#density) · [AI review](reviews/parameter-plateaux.md) · [parameter-plateaux.log](experiments/parameter-plateaux.log)

**L3.** Written proof; finite classification and rational comparison independently checkable.

Proof inputs. The finite stability criterion and an eventual bound on F(a+1) are combined with Mertens’ reciprocal-prime formula, then theta decreases to 38/59.

Attribution. Project application of prime-factor densities to the graph partition.

Dependencies in this register: [SP-TRANSITION](#sp-transition) · [SP-UP](#sp-up).

<a id="sp-four"></a>

## SP-FOUR · Four consecutive equal partitions

A set of starting parameters of positive lower natural density has four consecutive graphs with identical component partitions and hence identical $m$.

[Four consecutive parameters (unnumbered note, §3)](topics/sum-product/plateaux.md#blocks) · [AI review](reviews/parameter-plateaux.md)

**L3.** Written proof with published triple-prime-factor input.

Proof inputs. Use the large-prime sufficient condition with a strictly larger exponent and Tao–Teräväinen Theorem 1.12. The proof does not use the numerical plateau density bound.

Attribution. Project use of Tao–Teräväinen Theorem 1.12.

Dependencies in this register: [SP-TRANSITION](#sp-transition) · [SP-UP](#sp-up).

<a id="sp-jumps"></a>

## SP-JUMPS · Jumps on every sufficiently large dyadic block

For every fixed $\varepsilon>0$ each sufficiently large $(X,2X]$ contains $\gg_\varepsilon X^{21/59-\varepsilon}$ parameters with $m(a+1)-m(a)\ge4$.

[Dyadic jumps (unnumbered note, §3)](topics/sum-product/plateaux.md#blocks) · [AI review](reviews/parameter-plateaux.md) · [component-values.csv](experiments/component-values.csv)

**L3.** Written telescoping argument; no bound forcing unbounded individual jumps.

Proof inputs. The no-balanced-divisor argument gives a lower density on each dyadic block. Telescoping m and bounding a single increment give the frequency estimate.

Attribution. Project consequence of dyadic plateau density and the uniform upper bound.

Dependencies in this register: [SP-PLATEAU](#sp-plateau) · [SP-UP](#sp-up).
