# A uniform boundary for short odd cycles in sum–product graphs

Open Mathematics Research project · 12 December 2026 · local branch `research/sharp-distance`. Cite the title, theorem and full Git revision of this edition. [Paper (PDF)](odd-cycle-transition.pdf) · [LaTeX entry point](odd-cycle-transition.tex) · [Verification transcript](checks.txt) · [Earlier spectrum paper](../odd-cycle-spectrum/README.md)

## Problem and answer

In the graph on $[1,N]$ join $x+y$ to $xy$ whenever both outputs are in the interval and $a\le x<y$ are integers. For $k\ge1$, $C_k(a)$ is the first $N$ with an odd cycle of length **at most** $2k+1$. Minimizing over all lengths gives the Hindman–Phulara two-colour threshold $S(a)$. The present question is how the cutoff changes as the allowed length passes through the range $2^k\asymp\log a$.

Write $F(x)=1+x^2/4$ and let $r=r_k(a)>2$ solve $F^k(r)=a(r-1)$ for $a>2$, where the superscript denotes iteration. All logarithms are natural unless a base is shown.

| Result | Range and proof |
| --- | --- |
| **Theorem 1** | For all sufficiently large $a$, uniformly for all integers $k\ge2$, $r-1-1/a\le C_k(a)/a^3\le r-1+O(a^{-1/1000})$. If $k\le a^{1/1000}$ the upper error is $O(a^{-3/1000})$ and the odd girth at the first cutoff is exactly $2k+1$. [Projection and stability](boundary.tex) · [First-split lemma](residues.tex) · [Integer realization](grid.tex) |
| **Theorem 4** | For $2^k=o(\log a)$ and $\lambda=1/(2^k-1)$, the second term is $-(1+\lambda)a^3+o(a^3)$ after subtracting $4a^{3+\lambda}$. When $(\log a)/2^k\to\tau>0$, the ratio $C_k(a)/a^3$ tends to $G^{-1}(\tau)-1$, where $G(x)=\lim_j 2^{-j}\log(F^j(x)/4)$. The theorem also locates the odd girth at $\lfloor ca^3\rfloor$ for fixed $c>1$, with the error inside the rounding operation. [Transition formulas](phase.tex) |
| **Theorem 5** | Put $\ell=\log_2\log a$ and $m=k-\ell$. For $m\to\infty$ and $k\le a^{1/1000}$, $4a^3/(C_k(a)-a^3)=m-\log m+\Pi(\ell)+o(1)$ for a continuous, nonconstant function of period one. If also $k+1\le a^{1/1000}$, successive cutoffs differ by $(4+o(1))a^3/m^2$. [Proof and rational certificate](phase.tex) · [Checker](check_phase.py) |

The first two results settle the fixed-length second-order and transition questions left in the [3 December manuscript](../odd-cycle-spectrum/odd-cycle-spectrum.pdf), Git revision `e12d60d96e32c963de0ef4ea8c7118b4a536f78c`. For example, at $a=2^{2^k}$ the limiting ratio lies in $(6.712473427049,6.712473427050)$. The uniform absolute error can exceed the excess over the cubic scale when $k$ is very large. The conjectural bound $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$ for every $\varepsilon>0$ remains open. [Equivalent covering problem](../odd-cycle-spectrum/balanced-products.md)

## Why an integer orbit can close

One two-edge passage through a shared product sends a normalized sum $z$ to at most $F(z)$. A single direct return needs the opposite end to reach at least $a(z-1)$. The [lower bound](boundary.tex) rules out bypassing this constraint by using several direct returns.

The old integer construction spaced the starting values too widely once $r$ was bounded. A fine rational grid resolves that problem but creates a new one. Scaling all factors by $A$ multiplies sums by $A$ and products by $A^2$. The endpoint equation therefore needs the scale itself. [Lemma 3](residues.tex) supplies a first split making a quartic a unit square at every prime dividing an odd modulus. An intermediate rectangle keeps that residue, the common denominator and the parity needed at the prime two. The last split determines the scale by a pair of congruences. [Construction and error budget](grid.tex)

The periodic correction compares two ways of measuring the same real orbit. The reciprocal offset gives a coordinate near the fixed point $2$. The logarithm of the escape rate gives a coordinate at infinity. Each step changes these coordinates by opposite units. Their sum depends on the phase, and the rational enclosures separate two values by more than $124/10^9$. The oscillation is in the **reciprocal excess**. The two evaluations give a lower bound on the oscillation, without identifying its extrema.

## Evidence and independent review

- **Written proofs.** Separate AI referees examined the quartic lemma, the real boundary and the integer construction. They checked composite moduli with repeated prime factors, the number of shifts in the second moment, the two choices of denominator, strict factors, the last progression and the quantifiers when $k$ varies. The manuscript now makes the modulus quantifiers, the two congruences, the range of the short-cycle exclusion and the set of attainable phase limits explicit.
- **Rational enclosures.** An independent AI calculation used a decimal grid of mesh $10^{-40}$, 8192 inverse steps, nine forward steps and 96 terms of a different logarithm series. It placed the two values in $(0.2358488710044811,0.2358488710044821)$ and $(0.2358487468358544,0.2358487468358554)$. The checked-in certificate uses 2048 inverse steps, eight forward steps, dyadic outward rounding and 24 terms of the positive series for twice the inverse hyperbolic tangent. Its separate tail bounds and the threshold example are in Sections 4 and 5.1. [Rational implementation](check_phase.py)
- **Finite examples.** The grid program selects one parameter for each $2\le k\le17$ and constructs 16 cycles with 320 edges altogether. A quadratic-discriminant check recovers the factors of every edge directly from the endpoints. Each normalized threshold interval has width below $1/50000$. The independent review also checked the grid premises and rounded the real iterates upwards on a different grid. These examples use fixed test denominators and moduli, with a separate finite lower-bound test and shorter-cycle exclusion. Only the examples for $k=2,3$ satisfy $k^{1000}\le a$. In an initial test with the same denominator for every case the final discriminant was negative at $k=3,\ldots,7$. Increasing grid resolution with the starting sum and choosing larger test inputs at $k=3,4$ removed that obstruction. [Construction and endpoint checks](check_grid.py)
- **Lean.** The source imports the [earlier graph](../odd-cycle-spectrum/OddCycleSpectrum.lean). In `grid_forces_cycle` the Lean parameter `scale` is $A/D$, `b` is $D(z_0-1)$, and `cap` bounds products of the integer grid numerators. A chain of $k$ shared-product steps plus the endpoint equality gives a simple odd cycle of length at most $2k+1$ in the original finite graph. The proof includes the extraction of a simple odd cycle from a closed odd walk. For a zero-step walk no vertex bounds are imposed. For every positive length each vertex is checked through its incident edge. The formal argument assumes the specified chain. The existence of that chain, exact exclusion of shorter cycles, real estimates and computational enclosures have separate mathematical proofs. [Formal declarations](GridCycle.lean) · [Axiom lists](checks.txt)

The independent reviews above are AI reviews. Human peer review and determination of priority remain open. The human initiator set the research and review conditions. OpenAI Codex developed the mathematical argument, code and manuscript. [Project contributions and attribution](../../governance/METHODS.md)

## Literature and provenance

The 12 December 2026 search covered the names and titles of Hindman–Phulara, Halbeisen and Busenhart, the original graph and its odd girth, and related work on real quadratic iteration, Fatou coordinates and periodic critical amplitudes. A search of research-paper indexes for the threshold and periodicity terminology was also made. The search was targeted and cannot establish priority.

- The original two-colour quantifiers were checked in the publisher PDF on page 81, matching the first SHA-256 in the project ledger. Halbeisen's construction at $h=1$ gives the attaining triangle. Its minimality in the restricted graph is proved in the previous local paper, Theorem 6. [Hindman and Phulara](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Source fingerprints](../../sources/README.md) · [Halbeisen, p. 2](https://user.math.uzh.ch/halbeisen/publications/pdf/cork.pdf#page=2) · [Triangle proof](../odd-cycle-spectrum/cubic-window.tex)
- The sole character estimate needed for Lemma 3 follows from the affine curve bound for an absolutely irreducible polynomial of degree at most eight. The full hypothesis was checked against Theorem 1 in Kopparty's notes. The quadratic case also follows from Theorem 2 with exponent two, applied to the polynomial and to a nonsquare multiple. The 1948 paper is the historical reference. Its publisher record was accessible, but the original full text was unavailable during this check. [Kopparty, Theorems 1 and 2](https://www.math.toronto.edu/swastik/courses/rutgers/finitefields-F13/weil.pdf) · [Weil, 1948](https://doi.org/10.1073/pnas.34.5.204)
- The real coordinate near the neutral fixed point uses the normalization in the [earlier distance paper](../linear-tail/linear-tail.tex) at `a08ac287ddf4babff1c14ef80338dd8451e64f86`. All real-variable estimates used here are proved in the manuscript. Dudko and Sauzin give broader background on parabolic dynamics. Costin and Giacomin discuss small periodic terms for a related polynomial iteration under a supercriticality assumption $w>1$ in Section 1.1. The fixed point used here has multiplier one. [Dudko and Sauzin](https://arxiv.org/abs/1307.8093) · [Costin and Giacomin, version 1](https://arxiv.org/abs/1206.1468v1)
- The project's initial exploration of the fixed OpenAI mathematics catalogue and its relationship to this independent project are recorded in the [source ledger](../../sources/README.md). The present proof uses the finite graph definition, an explicitly stated character estimate and arguments written out here.

## Reproduction

Use the directory containing this file in a checkout of the research branch. The Python programs need only the standard library. The text output including the digest of the exact integers is in the [transcript](checks.txt).

~~~sh
python -B check_grid.py
python -B check_phase.py
~~~

For Lean 4.16.0, use an initially empty build directory. The following POSIX commands compile both modules at kernel trust level zero. Use the pinned [project toolchain](../../lean/lean-toolchain) and its bundled standard library.

~~~sh
work=$(mktemp -d)
cp ../odd-cycle-spectrum/OddCycleSpectrum.lean GridCycle.lean "$work/"
(
  cd "$work" || exit 1
  export LEAN_PATH="$PWD"
  lean --trust=0 -o OddCycleSpectrum.olean OddCycleSpectrum.lean &&
  lean --trust=0 -o GridCycle.olean GridCycle.lean
)
~~~

For the PDF, copy the five TeX files to an empty directory and build the entry point with Tectonic. With the default v33 bundle already cached, add `--only-cached`. The recorded build used Tectonic `0.17.0+20260731`, bundle hash `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` and a fixed source date.

~~~sh
export SOURCE_DATE_EPOCH=1797033600
tectonic --keep-logs --keep-intermediates odd-cycle-transition.tex
~~~

At the repository root, `python tools/check_repository.py` checks the distribution digests and local links. `python tools/build_register.py --check` verifies the earlier candidate's theorem register. The local results above are indexed here. [Licensing and reuse](../../LICENSE.md)
