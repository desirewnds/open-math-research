# Open Mathematics Research

**Current topic · The two-colour sum–product threshold**  
[中文](README.zh-CN.md) · [Manuscripts](papers/README.md) · [Theorem register](RESULTS.md) · [Verification](verification/README.md) · [Citation](CITING.md)

This independent research archive collects proofs, Lean sources, finite certificates and review records for questions in arithmetic combinatorics. Its first topic is the threshold $S(a)$ of Hindman and Phulara. For a positive integer $a$, this is the first $N$ such that every two-colouring of $[1,N]$ has some $a\le x<y$ with $x+y,xy\le N$ and the two outputs the same colour. The factors can have either colour. [Original question](https://doi.org/10.4310/JOC.2013.v4.n1.a4)

## Results and proofs

Join two distinct factor sums when admissible pairs have the same product. For $a\ge32$, let $m(a)$ be the smallest vertex of the component containing all sums at least $6a+30$. Then

$$
S(a)=a^2\bigl(m(a)-a-1\bigr).
$$

| Subject | Result | Complete proof |
| --- | --- | --- |
| Exact threshold | $a^2\mid S(a)$ for all positive $a$, and $S(a)/a^3\to1$ as $a\to\infty$. The corrected entries are $S(53)=219102$ and $S(54)=224532$. | [Component formula](papers/sum-product.pdf) · [Corrections](governance/ERRATA.md) |
| Size of the excess | $(S(a)-a^3)/a^{5/2}\to\infty$ through all integers. For every fixed $\varepsilon>0$, the excess is $O_\varepsilon(a^{156/59+\varepsilon})$. Its true order is open. | [Lower bound](papers/second-order-lower-bound.pdf) · [Upper bound and conditional improvement](papers/upward-paths.pdf) |
| Critical odd cycles | At $M=S(a)$ every simple odd cycle uses the same two-edge segment for $a\ge32$. Its shortest length is determined to bounded additive error throughout $M\le N<M+a^2$. | [Odd-cycle theorem](papers/critical-odd-cycles.pdf) |
| Adjacent parameters | The set of $a$ for which the complete component partition survives at $a+1$ has lower natural density greater than 44.007%. Both graphs use all positive integers as vertices. | [Plateau proof](topics/sum-product/plateaux.md) |

[Definitions and open questions](topics/sum-product/README.md) · [Statements, theorem numbers and dependencies](RESULTS.md) · [LaTeX sources and editions](papers/README.md)

## Verification and use

The exact finite threshold, square divisibility and the integer formulation of the leading asymptotic have Lean 4.16.0 proofs. The full analytic estimates, plateau density and odd-girth formula have written proofs with independent AI review. For these results the register identifies the specific Lean lemmas, where available. Finite calculations have separate inputs, certificates and checkers. Human mathematical peer review and priority confirmation are outstanding. [Coverage by result](verification/COVERAGE.md)

| For | Entry point |
| --- | --- |
| Reproducing a proof or a computation | [Clean build and arithmetic commands](verification/README.md) · [Lean definitions](lean/README.md) · [Computational materials](experiments/README.md) · [Actual local run](verification/RUN.md) |
| Assessing origin or attribution | [Original sources and searches](sources/README.md) · [Human and AI contributions and project stewardship](governance/METHODS.md) |
| Citing, correcting or extending the work | [Citation and machine-readable metadata](CITING.md) · [Report an error or contribute](CONTRIBUTING.md) · [Changes](CHANGELOG.md) · [Rights](LICENSE.md) |

The collective author is **Open Mathematics Research project**. Cite tag `v0.1.0-rc.1` for the verified mathematical sources. The maintainer is **desirewnds**. Project code is licensed under MIT and manuscripts under CC BY 4.0. [Report an error in Issues](https://github.com/desirewnds/open-math-research/issues) · [Licence scopes](LICENSE.md) · [Errata](governance/ERRATA.md) · [Publication record](governance/RELEASE.md)
