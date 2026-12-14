# Arithmetic barriers in the two-colour sum–product problem

Open Mathematics Research project · 12 December 2026 · local research branch `research/sharp-distance`. Cite the title, theorem number and full Git revision. This edition follows `f38dfb6013cfdabfee1c624b32a529461fc5d969` and leaves the candidate register unchanged.

[Paper (11 pages)](arithmetic-barriers.pdf) · [LaTeX](arithmetic-barriers.tex) · [Checks and hashes](checks.txt) · [Previous real boundary](../odd-cycle-transition/README.md) · [Research history](../../RESEARCH_STATE.md)

## What forces a second term?

For every two-colouring of the integers from $1$ to $N$, require $x+y$ and $xy$ in the interval to share a colour for some integers $a\le x<y$. The first such $N$ is $S(a)$. Nothing is prescribed about the colours of the factors. All unsubscripted logs are natural.

**Theorem 1.** There is an absolute $c>0$ such that for every sufficiently large integer $a$,

$$
 S(a)-a^3\ge c\,a^{5/2}(\log a/\log\log a)^{1/4}.
$$

The [earlier bound](../../papers/second-order-lower-bound.tex) had logarithmic exponent $0.04303\ldots$ up to powers of $\log\log a$. The [upper estimate](../../papers/upward-paths.tex) remains $O_\varepsilon(a^{156/59+\varepsilon})$. The exponent $5/2$ up to arbitrary positive power losses and the exact order of the excess are open.

In the unrestricted graph $E_a$, two distinct sums are adjacent when admissible factor pairs of those sums have the same product. A crossing from $s$ to $s+j$ requires a factorization of $2s+j$ and satisfies $4aj<(s-2a)^2$. A cut close to $2a$ therefore needs a balanced product close to twice the cut. We find an interval with none. An avoiding colouring below the corresponding cutoff works irrespective of the length and direction of any proposed path. [Cut argument](cuts.tex) · [Threshold proof](threshold.tex)

The key calculation takes place before testing for any divisor. Impose a fixed small prime part equal to $i$ at every shift $N+i$, then simultaneously forbid medium primes at all $h$ shifts. At a prime $p>2h$ the survival probability for $N$ is $1-h/p$. For a factor pair $de=N+i$ the probability is $(1-h/p)(1-1/p)$. Removing small prime factors from the candidate divisor gives the same extra factor $1-1/p$ at small primes. Truncated inclusion–exclusion on successive blocks of primes makes these model calculations valid with a growing number of shifts. The resulting relative upper bound for a bad block is $O(h^2\log h/\log a)$ in the threshold application. The square root relating jump size to initial offset gives the fourth root in Theorem 1.

## Results and dependencies

- **Theorem 3** quantifies when one integer cut $L$ can be crossed. For $Y=2L+1$, minimize $\max(e/\sqrt Y,\sqrt{1+|de-Y|})$ over positive integers $d\le e$ and call the minimum $R$. If $A(L)$ is the largest admissible factor cutoff for crossing, $L-2A(L)\asymp\sqrt L R$ for large $L$. When $D=L-2a=o(L)$ and $D/(\sqrt L R)\to+\infty$, the largest crossing jump is asymptotic to $D^2/(4a)$. Parity and strict inequalities are retained in both constructions. [Elementary proof](cuts.tex)
- **Lemma 4** counts pairs of residues in a hyperbolic strip with error $O_C(X^{1/3}+Y/(qM))$ for $1\le q\le M\le C\sqrt X$, $X\le Z\le2X$, $0<Y\le X$, $M<d\le2M$ and $Z<de\le Z+Y$. [Derivative, Fourier and counting estimates](count.tex)
- **Theorem 5** gives $YX^{-o(1)}$ or more starts $X<N\le X+Y$ with no divisor from $[U,V]$ at any shift $1\le i\le h$. Here $0<\varepsilon<1/12$ is fixed, $X^{1/3+\varepsilon}\le Y\le X/2$, $X^\varepsilon\le U\le V\le2\sqrt X$, $h\ge2$ is integral and $h^2\log(2hV/U)\le c_\varepsilon\log X$ with sufficiently small $c_\varepsilon$. Uses Lemma 4 and a finite sieve argument. [Proof](blocks.tex)
- **Theorem 1 and Corollary 6** use Theorem 5, the rectangle identity and empty-cut colouring. They do not require the converse in Theorem 3 or the typical estimates. With $B=(\log a/\log\log a)^{1/4}$, the graph contains intervals of $\gg B^2$ consecutive isolated sums at offsets of order $\sqrt a B$. For $k\ge C\sqrt a/B$, $C_k(a)/a^3-(r_k(a)-1)\gg B/\sqrt a$ where $C_k$ allows odd cycles of length at most $2k+1$, $F(x)=1+x^2/4$ and $F^k(r_k)=a(r_k-1)$ with $r_k>2$. This lower bound leaves open where the loss first sets in. [Proof](threshold.tex)
- **Theorem 2** describes the largest upward jump $J_a(E)$ at sum $2a+E$, zero if none. The loss $\Delta=E^2/(4a)-J_a(E)$ has scale $b=(T/\log T)^{2/3}$ in probability. Put $T=D/\sqrt X$, sample $E$ uniformly on the integers of $[D,2D]$, and fix $0<\varepsilon<1/40$. If $a$ is independently uniform on the integers of $[X,2X]$, the range is $(\log X)^{3/2+\varepsilon}\le T\le X^{3/10-\varepsilon}$. For arbitrary fixed $a=X$, use $X^{1/4+\varepsilon}\le T\le X^{3/10-\varepsilon}$. For fixed $0<c\le1$ the limiting lower and upper probabilities of $\Delta\le cb$ are between constant multiples of $c^{3/2}$. For fixed $C\ge1$ the limiting upper probability of $\Delta>Cb$ is $O_\varepsilon(C^{-3/2})$. Uses (2)–(3), Lemma 4, joint residue counts and a second moment. [Counting](steps.tex) · [Sampling and parity](sampling.tex)
- **Equation (22)** gives $J_{r^2}(rk)=\lfloor(k^2-1)/4\rfloor$ for integers $r\ge2,k\ge3$, directly from (2) and the strict real bound. [Example and remaining questions](notes.tex)

## What the checks establish

[GapBarrier.lean](GapBarrier.lean) imports [WindowBarrier](../../lean/WindowBarrier.lean). The five new statements pass from divisor exclusion to table exclusion, then to an uncrossed cut, an isolated vertex and lower bounds on every finite forcing cutoff. In the proof of Theorem 1 take the Lean parameters $b=N$, $M=4D$, $lo=\lfloor a/D\rfloor$, $hi=\lfloor2\sqrt X\rfloor$ and $K=\lceil h/64\rceil$. Thus $lo\,M\le4a\le N$, $N+h<(hi+1)^2$ and $D^2\le aK$. The strict left margin and inclusive right margin hold for every cut in (12) once $h$ is large. Lean's adjacency predicate permits a vertex to be adjacent to itself. The isolation theorem rules out every distinct neighbour.

[SquareSteps.lean](SquareSteps.lean) uses [GraphBridge](../sharp-tail-distance/GraphBridge.lean) and the rectangle. Its two theorems construct the step for $a=r^2,E=r(u+v)$ with $0<u<v$, and prove maximality if $v-u\le2$. Taking $u=\lfloor(k-1)/2\rfloor$, $v=k-u$ yields (22). All seven new declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The existence of sifted blocks, asymptotic inequalities, distribution estimates and analytic arguments have written proofs, outside this Lean coverage.

[Integer enumeration](check_arithmetic.py) compares all upward neighbours at 4,158 starting sums with direct enumeration by product. It checks 10,332 integer inverse coordinates, 647 local counts and five divisor-free blocks at four distinct starts. The finite examples have their own parameters, including sifting only up to $3h$. The last cut $L$ gives $a^2(L-a)$ by the imported colouring lemma, stronger when $L>2a+D$ than the $a^2(a+D)$ conclusion in `threshold_of_divisor_block`.

The original equally spaced sample had all losses identical at two square parameters. Equation (22) explains the alignment. A second sample adds 37 to each $a$ and maps the SHA-256 of the specified index string into $[D,2D]$. The 512 values illustrate exact individual losses. Neither grid is a substitute for uniform sampling. [Independent method](verify_arithmetic.py) counts multiples by differences of floors and solves a quadratic discriminant for each candidate jump, including 928 small square cases. The compared digest uses ASCII lines `a E J loss_numerator` followed by LF, with loss numerator $E^2-4aJ$.

## Audit and limits

Independent AI contexts examined the growing sieve, hyperbola estimate, typical law, complete mathematical proofs and finite semantics. The reviews led to the following corrections and checks.

- The total reciprocal prime sum on $(v,v^2]$ is at most two by disjointness of multiples. This covers $h=2,3$ in the growing sieve. The lower truncation can assign a modulus a coefficient as large as the number of nonempty prime blocks plus one.
- A fixed smoothing width $X^{-1/6}$ fails to give the proposed error at $M=X^{3/8}$. The proof uses $X^{1/3}/(2M)$ above the trivial range.
- The inverse in (21) uses the floor of $R(n)$ on the positive branch. A ceiling gives an extra unit for nonintegral $V$. The strict upper endpoint is tested separately.
- Two consecutive members of the set of uncrossed cuts may be separated by a crossed cut. At $a=6$ the cuts 16 and 18 are uncrossed, while $8\cdot9=6\cdot12$ crosses 17. Isolation uses adjacent integer cuts.
- The real lower divisor endpoint $a/D$ rounded upwards need not give $4D\lceil a/D\rceil\le N$. Section 5 includes the floor in the interval to fit the exact Lean premise. The first Lean build also used an unavailable contradiction tactic. The final files use the distribution's decidable contradiction principle and were rebuilt from source.

The remaining difficulty for the original exponent is uniform coverage by products with both factors within $X^{o(1)}$ of $\sqrt X$ in a multiplicative sense. [Precise equivalence and both directions](../odd-cycle-spectrum/balanced-products.md). Typical jumps do not imply this coverage or reachability along a sequence of dependent steps. A next question is whether successive admissible centres can be joined with a common endpoint near the beginning of the infinite component.

### Literature and attribution

On 12 December 2026, targeted searches of the web and research indexes covered the named Ramsey problem, balanced products, gaps and divisors in short intervals, and step losses. The primary [Hindman–Phulara article](https://doi.org/10.4310/JOC.2013.v4.n1.a4) defines the quantifiers and gives the earlier lower bound in Theorem 3.1. [Chan, Section 6](https://arxiv.org/pdf/0709.2723#page=6) asks for a product in a one-sided interval for each sufficiently large input. Theorem 5 obstructs much shorter intervals and permits widening the divisor range. [Kowalski–Kuperberg](https://people.math.ethz.ch/~kowalski/multiplication-gaps.pdf) study the list of gaps in a whole multiplication table. The paper supplies proofs of the analytic estimates used for the new results. The [previous upper bound and its inputs](../../sources/short-divisors.md) are background. No external formal proof is imported. See the [upstream snapshot ledger](../../sources/README.md) and [contribution record](../../governance/METHODS.md).

The human initiator set the question and standards. OpenAI Codex developed the mathematics and artifacts. The checks above include independent AI review. Human peer review and priority remain unconfirmed.

## Reproduction

Use a fresh checkout of this revision. From this directory with Python 3.13.7 and the [pinned Lean toolchain](../../lean/lean-toolchain), run the following without Python optimization.

~~~sh
python -B check_arithmetic.py
python -B verify_arithmetic.py
python -B replay_lean.py --lean /path/to/lean-4.16.0/bin/lean
~~~

The [replay](replay_lean.py) creates an empty temporary directory, sets the project search path to it and compiles eight source modules with `--trust=0`. It checks imports, unfinished proof markers and all 34 printed axiom lists. Use the actual compiler binary for the target toolchain.

For the paper, copy the eight TeX files to an empty directory. Use Tectonic 0.17.0+20260731 with the cached default bundle v33 and the environment below. The local build used Windows x64. The compiler printed a system Fontconfig diagnostic. The final LaTeX log was clear of missing characters, overfull and underfull boxes, unresolved references and label warnings. All pages were rendered for inspection.

~~~sh
export SOURCE_DATE_EPOCH=1797033600
tectonic --only-cached --keep-logs --keep-intermediates arithmetic-barriers.tex
~~~

At the repository root run `python -B tools/check_repository.py` for digests and links and `python -B tools/build_register.py --check` for the earlier candidate register. [Licensing](../../LICENSE.md)
