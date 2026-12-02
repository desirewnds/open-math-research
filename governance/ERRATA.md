# Numerical corrections and changes in mathematical status

Hindman and Phulara’s 2013 Table 3 (journal page 84) is the source of the original entries. The project compared all 105 rows in the publisher’s PDF. The two differences below are proposed corrections with local proofs. The project has no record of acceptance of a journal corrigendum. [Original paper](https://doi.org/10.4310/JOC.2013.v4.n1.a4)

| $a$ | Printed threshold | Corrected threshold | Evidence |
| ---: | ---: | ---: | --- |
| 53 | 210675 | 219102 | `interval53` and a direct original-graph colouring below the corrected endpoint |
| 54 | 215784 | 224532 | `interval54` and a direct original-graph colouring below the corrected endpoint |

For both endpoints a certificate also gives a concrete odd cycle at the cutoff. Conjecture 3.4 of the paper asks for $a\mid S(a)$; square divisibility appears as an observation about the table. The early small entries are reproduced results. The cutoffs at 32 and 106 have additional original-graph certificates. Their individual numerical endpoints are not listed as separately compiled Lean declarations. [Proof and table](../papers/sum-product.pdf) · [Direct Lean corrections](../lean/FiniteCorrections.lean) · [Finite certificates](../experiments/certificates.json) · [Table comparison](../experiments/compare_source_table.py)

The first paper asked whether $m-2a=O(\sqrt a)$. The second paper proved divergence after division by $\sqrt a$. The upper exponent $8/3$ quoted in the second paper was improved in the third. The critical-cycle proof restricts a central two-step construction to sufficiently large $a$; the proof review gives a counterexample at 32 to the stronger small-parameter claim. The finite structural theorems keep their stated $a\ge32$ ranges. [Blind proof review](../reviews/critical-girth-proof.md)

Report further errors with the result ID and the earliest failed step. Retain the previous version and name the statements that use it. [Reporting procedure](../CONTRIBUTING.md)
