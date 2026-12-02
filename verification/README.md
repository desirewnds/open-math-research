# Reproduce the results

Start at the repository root with Python 3.10 or later; the recorded arithmetic used Python 3.13.7. The arithmetic suites use only the standard library. The Lean project uses the libraries bundled with Lean 4.16.0. [Statement-level scope](COVERAGE.md) · [Local acceptance record](RUN.md)

| Command | What the command verifies |
| --- | --- |
| `python tools/check_experiments.py core` | All 35 finite endpoint certificates, the 14 independent cut certificates, the finite plateau classifications and the exact rational density comparison |
| `python tools/check_experiments.py full` | Everything in core, regeneration of the endpoint witnesses and published project CSVs, independent finite windows, and the complete path at $a=10^{10}$ |
| `python tools/build_register.py --check` | Resolves each theorem locator and Lean declaration against source, checks the proof-dependency graph for cycles and verifies the generated mathematical register |
| `python tools/check_repository.py` | Verifies local navigation, historical file bytes, distribution boundaries and the [edition checksum manifest](SHA256SUMS) |

### Lean from a clean tree

Install the exact [official Lean 4.16.0 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.16.0). With `lean` and `lake` on PATH run:

~~~sh
python tools/check_lean.py
~~~

A standalone distribution can be selected with `--bin /path/to/lean-4.16.0/bin`. The checker confirms the actual version, copies the 15 source modules and three configuration files into a new temporary directory, unsets `LEAN_PATH`, and executes `lake -v build`. The Lake configuration supplies `--trust=0`. The checker requires every requested `#print axioms` report, resolves private declaration names and rechecks the fully qualified result-index declarations in a separate Lean invocation and checks the union against `propext`, `Classical.choice` and `Quot.sound`. The accepted proof sources contain no unfinished proofs or custom axioms. The Lean kernel and distribution remain part of the trusted base. The full odd-girth asymptotic, external analytic estimates and plateau density arguments are written proofs. [Definitions, statements and semantic audit](../lean/README.md) · [Historical clean transcript with private path prefixes redacted](../lean/clean-build.log)

### Independently reproduce the printed-table comparison

Download the [publisher’s PDF](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864788095873026-1805864788095873026-8ba97a523d8b33da41948d3787fb627e.pdf) into a directory outside the checkout. In a virtual environment install `pypdf==6.21.4`, then run `python experiments/compare_source_table.py /path/to/article.pdf`. The publisher serves PDF wrappers whose bytes can differ between downloads. The checker prints the full input hash, checks the article and table headers on journal page 84, and authenticates all 105 printed pairs against a fixed table digest. It requires precisely the two documented discrepancies against the computed thresholds. [Correction record](../governance/ERRATA.md)

### Manuscripts and citation metadata

Rebuild the four preprints with `python tools/build_papers.py --engine latexmk --output .build/papers`. A TeX Live install with LaTeX, AMS packages, Booktabs, Geometry and Hyperref suffices. An alternative is `--engine tectonic`, with `--cached` available for an existing local bundle cache. Original reviewed assets, which use their historical bytes, are listed separately. [Editions](../history/README.md)

For CFF validation use PyYAML 6.0.3 and jsonschema 4.25.1 (the local run used rpds-py 0.22.3), obtain the [official 1.2.0 schema](https://raw.githubusercontent.com/citation-file-format/citation-file-format/1.2.0/schema.json), then run `python tools/check_citation.py /path/to/schema.json`. The checker verifies the schema’s digest before validating the citation.

### What was enumerated

The direct threshold checker validates 4,526,104 admissible factor pairs below 35 cutoffs and an odd cycle at each cutoff. The recorded suite also covers 388 independent small cut windows, 14 large cut certificates, 253 small comparisons of two upward-component algorithms, 17 rows of exact upward data, 13 critical endpoints and 16 nearby cutoffs at four parameters. The large path verifier reads four actual integers per step and checks its terminal ray. Runtime and files used for this candidate are recorded separately from the historical runs. [Experiment notes](../experiments/README.md) · [Workflow source](../.github/workflows/verify.yml) · [GitHub Actions runs](https://github.com/desirewnds/open-math-research/actions/workflows/verify.yml)
