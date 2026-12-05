# Contributing and reporting errors

For a mathematical objection, identify the edition or Git revision, the [result ID](RESULTS.md), the printed theorem or source line, the exact hypothesis in question and the earliest inference that fails. A counterexample should specify all parameters. For a finite colouring, path or cut, include a small witness and the command that checks it. A proof gap is worth reporting even without a counterexample.

For a reproducibility problem, include the operating system, tool version, command, input digest, first error and expected output. Remove machine-specific paths and private information from shared logs. For a priority question, give the original source, edition, theorem number and quantifiers or hypotheses needed for comparison. [Reproduction commands](verification/README.md) · [References](sources/README.md)

Holders of this local candidate can return a report to the maintainer who supplied their copy. After a public repository exists, its Issues or a pull request can carry the report. Confirmed corrections enter the [errata](governance/ERRATA.md) with the affected result IDs, downstream statements, corrected scope and revision. Preserve the superseded edition and record the change in the [changelog](CHANGELOG.md).

For a new proof or computational improvement, explain what the argument uses and attach the smallest independently checkable evidence. Preserve the project’s exact inequalities and graph definitions. Update the relevant topic’s `results.json`, run `python tools/build_register.py`, and rerun the checks affected by the change. A claim of stronger formal coverage should name the Lean theorem and include its transitive axioms and a comparison of its statement with the paper. A new topic can have its own short index under `topics/` when it has reviewable material.

Identify all contributors and the origin and rights of any material you supply. Record AI assistance and the scope of any separate review. [Contribution policy](governance/METHODS.md) · [Rights](LICENSE.md)
