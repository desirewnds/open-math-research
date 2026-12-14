# Research updates · 后续研究

[中文研究记录](../RESEARCH_STATE.md) · [First-edition results](../RESULTS.md) · [First-edition source](https://github.com/desirewnds/open-math-research/tree/ef770af5b21d604679ac04ba7f47125e69ffda9f)

For the two-colour threshold $S(a)$, the main open question is how fast the excess $S(a)-a^3$ grows. The following results extend the first edition.

- **Lower bound · 余项下界** For every sufficiently large integer $a$, the excess is at least a constant times $a^{5/2}(\log a/\log\log a)^{1/4}$. The proof finds consecutive cuts that no equal-product path can cross. [Proof](arithmetic-barriers/README.md)
- **Equivalent problem · 等价问题** The exponent claim $S(a)-a^3=a^{5/2+o(1)}$ is equivalent to subpower growth of the maximum gap between successive products $de\le X$ with $d\le e\le 2d$. The equivalence has a Lean integer formulation. The common assertion remains open. [Theorems and formal statements](product-routes/README.md)
- **Odd cycles · 奇圈过渡** Let $C_k(a)$ be the first cutoff admitting an odd cycle of length at most $2k+1$. The transition paper gives a uniform approximation for $k\ge2$, including the range where $2^k$ is comparable to $\log a$. It resolves the transition question in the earlier spectrum paper. [Transition theorem](odd-cycle-transition/README.md)

Each manuscript links to its own proof scope and replay instructions. Lean coverage applies to the statements identified there. Human peer review and priority confirmation are pending. Earlier papers and logs retain their original revision identifiers. For older references to the candidate tag, use the first-edition source above. The project checksum manifest covers this distribution.

## Threshold bounds and product gaps · 阈值与乘积间隔

- [Balanced product gaps and paths of nearly maximal jumps](product-routes/README.md) · [PDF](product-routes/product-routes.pdf)
- [Arithmetic barriers in the two-colour sum–product problem](arithmetic-barriers/README.md) · [PDF](arithmetic-barriers/arithmetic-barriers.pdf)

## Odd cycles and path lengths · 奇圈与路径长度

- [A uniform boundary for short odd cycles in sum–product graphs](odd-cycle-transition/README.md) · [PDF](odd-cycle-transition/odd-cycle-transition.pdf)
- [The first short odd cycles in sum–product colouring graphs](odd-cycle-spectrum/README.md) · [PDF](odd-cycle-spectrum/odd-cycle-spectrum.pdf)
- [Sharp distance to the equal-product tail](sharp-tail-distance/README.md) · [PDF](sharp-tail-distance/sharp-tail-distance.pdf)
- [Arithmetic boundaries for equal-product paths](linear-tail/README.md) · [PDF](linear-tail/linear-tail.pdf)

## Crossing statistics · 越界统计

- [The logarithmic scale of equal-product crossings](crossing-scale/README.md) · [PDF](crossing-scale/crossing-scale.pdf)
- [Counting rare crossings between equal-product factor sums](rare-crossings/README.md) · [PDF](rare-crossings/rare-crossings.pdf)
- [The layers of a sum–product crossing](crossing-layers/README.md) · [PDF](crossing-layers/crossing-layers.pdf)
- [Pair correlations of equal-product crossings](crossing-correlations/README.md) · [PDF](crossing-correlations/crossing-correlations.pdf)
- [Changes of the minimum equal-product crossing sum](crossing-process/README.md) · [PDF](crossing-process/crossing-process.pdf)

## Witnesses, jumps and Pell families · 见证、跳点与 Pell 族

- [Lifetimes of equal-product witnesses and runs of crossing parameters](witness-lifetimes/README.md) · [PDF](witness-lifetimes/witness-lifetimes.pdf)
- [Minimizing factors and the spacing of equal-product crossings](record-spacing/README.md) · [PDF](record-spacing/record-spacing.pdf)
- [Square centres and clustered equal-product crossings](square-clusters/README.md) · [PDF](square-clusters/square-clusters.pdf)
- [Pell orbits and the distribution of inverse crossing gaps](pell-profile/README.md) · [PDF](pell-profile/pell-profile.pdf)
- [Pell neighbours of a minimum crossing sum](pell-neighbours/README.md) · [PDF](pell-neighbours/pell-neighbours.pdf)
- [Backward jumps of a minimum equal-product sum](pell-descent/README.md) · [PDF](pell-descent/pell-descent.pdf)
