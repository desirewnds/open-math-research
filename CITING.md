# Citing this work

For mathematical use, cite the **manuscript title, theorem label or section, result ID, edition and actual Git revision** of the copy you consulted. For software or data, cite the project, the program or dataset, and its version. The collective project name is a bibliographic label; the [contribution record](governance/METHODS.md) explains the human and AI roles.

For example, a citation to the finite threshold formula can read:

> Open Mathematics Research project. *Square divisibility of a two-colour sum–product Ramsey number*. 2 December 2026. Theorem 3 (SP-EXACT), `v0.1.0-rc.1`, commit `3654089fd038b667ae545c201ac7cccc329b97ad`.

For a permanent GitHub link to this example, use the commit-specific manuscript or the tagged source tree. [Manuscript at the cited commit](https://github.com/desirewnds/open-math-research/blob/3654089fd038b667ae545c201ac7cccc329b97ad/papers/sum-product.pdf) · [Tagged source tree](https://github.com/desirewnds/open-math-research/tree/v0.1.0-rc.1)

Use `git rev-parse v0.1.0-rc.1` to recover the candidate revision, or `git rev-parse HEAD` for a later checkout. The ZIP produced by `git archive` also carries the commit in its archive comment. Python exposes this value as `ZipFile(path).comment.decode("ascii")`. The machine-readable [CITATION.cff](CITATION.cff) describes the research collection. Cite Hindman and Phulara separately for the original question and numerical table. [Original paper](https://doi.org/10.4310/JOC.2013.v4.n1.a4)
