# Manuscripts

The four preprints below make up one mathematical investigation. The 2 December 2026 manuscripts were prepared in English. This local candidate (`0.1.0-rc.1`) provides editorial editions, and preserves the original final sources and PDFs targeted by the reviews. [Reviewed editions and checksums](../history/README.md) · [Result locations within each paper](../RESULTS.md)

| Question | Read | Scope of the proof |
| --- | --- | --- |
| Which component determines the first cutoff? | [Square divisibility of a two-colour sum–product Ramsey number](sum-product.pdf) · [TeX](sum-product.tex) | The finite-colouring equivalence, all-parameter divisibility, cubic bounds and the two original-table corrections |
| Can the excess stay at square-root scale? | [A growing second term for a two-colour sum–product Ramsey number](second-order-lower-bound.pdf) · [TeX](second-order-lower-bound.tex) · [Included joint-moment proof](short-interval-moment.tex) | Elementary divergence, a uniform quantitative estimate and a stronger lower bound in natural density |
| Can large factor sums always move upward? | [Short divisors and upward paths in a two-colour sum–product Ramsey problem](upward-paths.pdf) · [TeX](upward-paths.tex) | An unconditional upper bound, a separate implication from Chan’s conjecture, two-sided distances on a specified range and a large exact computation |
| What does a minimal colouring contradiction look like? | [The shortest odd cycles at a two-colour sum–product threshold](critical-odd-cycles.pdf) · [TeX](critical-odd-cycles.tex) | A common two-edge segment, an entire window of path descriptions, minimum cuts and odd girth within an additive constant |

The separate [English parameter-plateau proof](../topics/sum-product/plateaux.md) and [Chinese mathematical note](../problems/parameter-plateaux.md) cover component stability, lower density, consecutive parameters and jump frequency. This material was a reviewed research note in the original archive. [Independent review](../reviews/parameter-plateaux.md)

The two graphs are occasionally denoted by different letters across papers. The [notation guide](../topics/sum-product/README.md) identifies the vertices, edges and meaning of length in each. The [edition notes](../CHANGELOG.md) also identify questions answered by later companion papers.

To rebuild all four papers use `python tools/build_papers.py --engine latexmk --output .build/papers` from the repository root, or use `--engine tectonic` with the Tectonic binary on the search path. The build uses a new directory per paper and checks for unresolved citations. Font metrics and PDF bytes can vary with the engine. [Build, kernel and experiment instructions](../verification/README.md)
