# The first short odd cycles in sum–product colouring graphs

Open Mathematics Research project · 3 December 2026 · local research branch `research/sharp-distance`. Cite the manuscript title, the theorem number and the commit containing this edition. The [public candidate](https://github.com/desirewnds/open-math-research/tree/ef770af5b21d604679ac04ba7f47125e69ffda9f) is the earlier four-paper baseline. [Manuscript (PDF)](odd-cycle-spectrum.pdf) · [LaTeX source](odd-cycle-spectrum.tex) · [Verification transcript and digests](checks.txt)

For integers $a\ge2$ and $N\ge1$, join $x+y$ to $xy$ in $[1,N]$ whenever $a\le x<y$ and both outputs are at most $N$. A proper two-colouring avoids every monochromatic pair of outputs. The Hindman–Phulara threshold $S(a)$ is the first $N$ at which any odd cycle occurs. For $k\ge1$, $C_k(a)$ is the first $N$ at which **some simple odd cycle of length at most $2k+1$** occurs. For finite $a$, consecutive values of $C_k(a)$ can coincide. [Original paper](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Earlier threshold results](../../RESULTS.md)

## Results and dependencies

| Result | Statement and proof inputs |
| --- | --- |
| [Theorem 1](spectrum.tex) | $C_k(a)\sim4a^{3+1/(2^k-1)}$ as $a\to\infty$, along every sequence with $2^k=o(\log a)$. For fixed $k$, the shortest qualifying cycle at the first cutoff has exactly $2k+1$ edges eventually. A two-edge move through a shared product sends a normalized sum $z$ to at most $1+z^2/4$. A parametrized integer construction nearly attains the iterated bound and closes the cycle. The case $k=1$ uses Theorem 6. |
| [Theorem 2 and Corollary 3](spectrum.tex) | For fixed $k$ and $\lambda=1/(2^k-1)$, the lower limit of $(C_k(a)-4a^{3+\lambda})/a^3$ equals $-1-\lambda$. The upper witness for the lower limit runs along a subsequence. For fixed $k\ge2$, every qualifying cycle at $N=(4+o(1))a^{3+\lambda}$ has the same asymptotic factor sizes along its path of common products. These results use the recurrence bound and its equality conditions, with a separate integer construction for the lower limit. |
| [Theorem 4 and Corollary 5](cubic-window.tex) | For each fixed $C>1$, uniformly for $S(a)\le N\le Ca^3$, the odd girth equals $2\min_{2a+1\le s\le a+1+\lfloor N/a^2\rfloor}L_a(s)+2\log_2\log a+O_C(1)$. Here $L_a(s)$ counts steps between distinct sums through equal products to the interval $[6a+30,\infty)$, without a product cutoff. At $N=\lfloor(1+\delta)a^3\rfloor$ for fixed $\delta>0$ the answer is $2\log_2\log a+O_\delta(1)$. The proof uses the [threshold component and bounded return path](../../papers/critical-odd-cycles.tex). The moving-window corollary uses [distance Theorems 1 and 3](../sharp-tail-distance/sharp-tail-distance.tex). |
| [Theorem 6](cubic-window.tex) | For every $a\ge2$, the first triangle is unique and $C_1(a)=a^2(4a^2-2a-2)$. Its vertices in increasing order are $s=4a^2-a-1$, $B=a(s-a)$ and $a(B-a)$. The strict upper product bound and two lower product bounds give the exact integer endpoint. [Full Lean proof](OddCycleSpectrum.lean) |

The theorem numbers refer to the compiled manuscript. The power laws for maximum lengths 3, 5 and 7 have exponents $4$, $10/3$ and $22/7$. The transition at $2^k$ of order $\log a$ and a full second-order formula for $k\ge2$ remain open.

## Two questions about the unrestricted threshold

- At $N=S(a)-1$, let $Z(a)$ count labelled avoiding colourings. Then $\log_2 Z(a)/N\to\log(3/2)$. The smallest possible majority fraction tends to $1-\log(3/2)$. In a uniform avoiding colouring the majority fraction converges in probability to $1-\tfrac12\log(3/2)$. The note also gives the leading three-prime correction and the component-rank correction in terms of $m(a)-2a$. The proofs combine bipartite component orientations, the project’s connected tail and counts of integers with restricted prime factorizations. [Proof, definitions and source dependencies](avoiding-colourings.md) · [Exact integer checks](check_entropy.py)
- The desired bound $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$ for every $\varepsilon>0$ is equivalent both to an upward-edge bound at every sufficiently high sum and to a one-sided covering property of near-square products. The equivalence is proved. Its three assertions, and the density-one plateau conclusion derived from them, remain conditional. Independently, for all sufficiently large $a$ there are increasingly many distinct finite components below $m(a)$, each with increasingly many vertices. The construction, its quantifiers, the cut estimate and the distinction between vertex span and graph distance appear in the note. [Theorem 1, Corollary 2 and Theorem 3](balanced-products.md) · [Integer witnesses](check_balanced.py)

## Literature and review

Halbeisen's 2004 family at $h=1$ gives exactly the attaining triangle of Theorem 6. Hindman and Phulara report the smallest triangles for $3\le a\le9$ in the text and Table 4. The proof of Proposition 3.4.9 of Busenhart's thesis gives the earlier continuous triangle obstruction. Theorem 6 supplies a direct integer endpoint proof and equality analysis in the factor-restricted graph. [Halbeisen, §1, p. 2](https://doi.org/10.37236/1759) · [Hindman and Phulara, p. 85](https://nhindman.us/research/plustimesnumberspost.pdf#page=5) · [Busenhart, pp. 102–103](https://www.research-collection.ethz.ch/server/api/core/bitstreams/10cabf65-40ad-4846-a0ab-64a95939dff1/content#page=116)

The literature check on 3 December 2026 covered the original threshold paper, the pairwise-sums-and-products graph literature above and the external results cited in the two companion notes. The check establishes the stated overlaps. Priority of the general length spectrum and companion results remains unconfirmed. The project’s earlier use of the OpenAI catalogue is documented at its fixed revision. [Source history](../../sources/README.md) · [Project attribution](../../governance/METHODS.md)

Independent AI mathematical review covered the short-cycle estimates in the varying-$k$ range, integer constructions, second-order bound and factor profile. A separate pass traced both halves of the cubic-window proof, including the cutoff on the return path when the minimizing sum exceeds $m(a)$. The two companion notes received reciprocal independent AI review, including the near-square product collision count and the common cut isolating the finite components. There is no recorded human peer review. The three general asymptotic arguments and both companion notes have written proofs. The formalization covers the entire triangle theorem.

## Reproduce this edition

Use a checkout of this branch at the desired commit. The three Python commands below use the standard library. The colouring checker also imports the repository's versioned `experiments/sum_product.py`. Run the commands from this directory with assertions enabled. Tested with CPython 3.13.7 and Lean 4.16.0.

~~~sh
python -B check_spectrum.py
python -B check_balanced.py
python -B check_entropy.py 8 13 20 32 53 72 100
lean --trust=0 OddCycleSpectrum.lean
~~~

The spectrum checker enumerates every admissible pair up to the triangle cutoff for $2\le a\le10$. For $2\le a\le7$ it determines the first cutoffs for maximum lengths 3, 5 and 7 by bounded breadth-first search in the original graph, verifying both sides of each endpoint. Tiny instances also use independent simple-path enumeration. For $2\le k\le7$ the constructed cycles are checked edge by edge by inversion of the quadratic for the factors. The finite examples validate the formulas in those ranges. The general estimates follow from the proofs.

The Lean file imports only `Std`. Its natural-number predicate enforces distinct factors, the factor lower bound, both endpoint bounds and undirected adjacency. `three_cycle_iff` permits arbitrarily ordered distinct vertices, and `three_cycle_vertices` identifies their unordered set at the first cutoff. The transitive axiom sets for all six printed declarations appear in the transcript. They are contained in `propext`, `Classical.choice` and `Quot.sound`. [Lean source](OddCycleSpectrum.lean) · [Expected outputs and SHA-256](checks.txt)

For the PDF, place `odd-cycle-spectrum.tex`, `spectrum.tex` and `cubic-window.tex` together in an empty directory. With Tectonic, run the commands below in a POSIX shell. A first build may fetch the TeX bundle. After the bundle is cached, append `--only-cached` to the Tectonic command to reproduce the offline run. The recorded builds used Tectonic `0.17.0+20260731`, bundle `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` and a fixed source date. The source also supports ordinary LaTeX builds with the listed packages.

~~~sh
export SOURCE_DATE_EPOCH=1796256000
tectonic --keep-logs --keep-intermediates odd-cycle-spectrum.tex
~~~

The local research materials use the [project licensing terms](../../LICENSE.md). Cite the local Git revision when reporting a result from this directory. Use the [project’s erratum procedure](../../CONTRIBUTING.md) and give the manuscript title, theorem number and revision.
