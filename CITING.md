# Citing this work

For mathematical use, cite the **manuscript title, theorem label or section, result ID, edition and actual Git revision** of the copy you consulted. For software or data, cite the project, the program or dataset, and its version. The collective project name is a bibliographic label; the [contribution record](governance/METHODS.md) explains the human and AI roles.

For example, a citation to the finite threshold formula can read:

> Open Mathematics Research project. *Square divisibility of a two-colour sum–product Ramsey number*. Repository edition 0.1.0-rc.1, 2 December 2026, Theorem 3 (SP-EXACT). [first edition, documentation revision `ef770af`](https://github.com/desirewnds/open-math-research/tree/ef770af5b21d604679ac04ba7f47125e69ffda9f).

The original publication is recorded at commit `436c5a6`. For another checkout, record the output of `git rev-parse HEAD` to identify the exact revision. In a distributed Git archive ZIP, the archive comment records the same full commit ID. Python exposes this value as `ZipFile(path).comment.decode("ascii")`. A published copy should also cite its actual release URL or archived DOI once assigned. The machine-readable [CITATION.cff](CITATION.cff) describes this research software and archive. It omits a release date, DOI and repository URL until a public record exists. Cite Hindman and Phulara separately for the original question and original numerical table. [Original paper](https://doi.org/10.4310/JOC.2013.v4.n1.a4)
