# Historical editions and evidence

The chronological [research notebook](../RESEARCH_STATE.md) records changes of direction and the statements known at each research stage. The [current theorem register](../RESULTS.md) supplies the claims and coverage for the repository edition. Mathematical research notes, unsuccessful approaches, comparison data and review reports are retained in their original topic directories. [Reviews by subject](../reviews/README.md)

| Reviewed paper | Surviving pre-publication documents |
| --- | --- |
| Square divisibility | [Original final TeX](reviewed/papers/sum-product.tex) · [PDF](reviewed/papers/sum-product.pdf) |
| Growing second term | [Original final TeX](reviewed/papers/second-order-lower-bound.tex) · [Included joint-moment proof](reviewed/papers/short-interval-moment.tex) · [PDF](reviewed/papers/second-order-lower-bound.pdf) |
| Short divisors and upward paths | [Original final TeX](reviewed/papers/upward-paths.tex) · [PDF](reviewed/papers/upward-paths.pdf) |
| Shortest odd cycles | [Original final TeX](reviewed/papers/critical-odd-cycles.tex) · [PDF](reviewed/papers/critical-odd-cycles.pdf) |

All nine files are preserved byte for byte and covered by the [historical SHA-256 manifest](reviewed/SHA256SUMS). These are the retained final assets for the historical proof reviews. Some reports also refer to intermediate drafts or to individual amendments. The [candidate PDFs](../papers/README.md) carry their own editorial changes and checksums. Build-path prefixes in the shared historical Lean log have been redacted. The local, private preservation copy retains the original directory, including unedited logs and third-party inputs.

### References whose source bytes are unavailable

Three intermediate TeX digests occur in the historical review records. Their corresponding bytes were absent from the working archive and its preservation copy. The digests remain here so that a future recovery can be checked.

| SHA-256 | Referenced review |
| --- | --- |
| `09c278a75e6863aa40804e16a358d7f30e6839babc41abefa8e8c4c408729b09` | [First manuscript review](../reviews/manuscript-referee.md) |
| `1e328ec6203681317021b24415a78258aefea2d761cf683405533acb5735a4bc` | [First paper, amended draft](../reviews/manuscript-referee.md) |
| `39f695db00f149967d7d3200bcdeedc553b9d8c7863778361fbbdbca434d48be` | [Second paper, initial draft](../reviews/second-order-manuscript.md) |

The review of the first paper distinguishes the earlier full draft from the focused recheck of the amended corollary. The large upward-path digest in the computational record identifies the generated stream of steps. A separate distribution digest in the formal audit identifies the externally supplied Lean compiler archive. [Finite path verifier](../experiments/README.md) · [Toolchain](../lean/README.md)
