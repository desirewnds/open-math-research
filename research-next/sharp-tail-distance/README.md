# Sharp distance to the equal-product tail

Local research manuscript, 3 December 2026. Collective author **Open Mathematics Research project**. This work continues the public candidate at tag `v0.1.0-rc.1` on a separate branch, `research/sharp-distance`. The research source revision is the Git commit containing this document. [Paper (PDF)](sharp-tail-distance.pdf) · [LaTeX](sharp-tail-distance.tex) · [Public baseline](https://github.com/desirewnds/open-math-research/tree/ef770af5b21d604679ac04ba7f47125e69ffda9f)

Two distinct integers are joined if each is the sum of a pair of distinct integers at least $a$ and the two products agree. Write $E=s-2a$ and let $L_a(s)$ count the fewest edges from $s$ to a sum at least $6a+30$, allowing steps in either direction. The baseline gave a two-sided estimate up to constant factors. The new paper identifies a second term and explains why almost shortest paths have a common shape. [Earlier distance proof](../../papers/upward-paths.tex)

| Result and hypotheses | Proof and dependencies | Verification |
| --- | --- | --- |
| For every $a\ge1$, $1\le D\le4a$, every path from $2a+D$ to the tail has at least $4a/D+\log(4a/D)+D/(8a)-3/2$ edges. An unreachable target has distance $+\infty$. | Theorem 1, (1). Exact factor identity (3), monotonicity of the corrected reciprocal potential up to the first crossing of $4a$. | Independently reconstructed. Identity and strict jump bound checked in Lean, including a statement for the published adjacency predicate. The real-variable inequality has a written proof. |
| Uniformly for sufficiently large $a$ and $a^{3/4}\le D\le a$, $L_a(2a+D)=4a/D+\log(a/D)+O(1)$. More generally (2) gives an increasing witness of length at most $4a/D+\log(a/D)+O(1+a^3/D^4)$ for $10a^{2/3}\le D\le a$. | Theorem 1, (2), and Lemma 2. Round the rectangle parameter, bound the missed fraction of each quadratic jump and sum the losses along the constructed path. Elementary proof. | A second construction was found in independent review. Four path streams at $D=a^{3/4}$ were replayed against the original definitions. |
| For every fixed $\varepsilon>0$, along $a^{38/59+\varepsilon}\le D=o(a)$, the maximal upward jump is asymptotic to $D^2/(4a)$ and the tail distance to $4a/D$. For fixed $\lambda>1$, first passage to offset at least $\lambda D$ takes $(1+o(1))(4a/D)(1-1/\lambda)$ steps. | Theorem 3. Lemma 2, an odd-denominator reciprocal sum, Bourgain's exponent pair, Erdős–Turán discrepancy, and Theorem 1 to finish the path. | Independent reconstruction and manuscript review. The external analytic estimates and their application are supported by the written proof. |
| On any path **starting at** $2a+D$ and ending in the tail with $n\sim4a/D$ steps, $D/E_i$ is uniformly within $o(1)$ of $1-i/n$. Almost all steps approach the envelope and have nearly balanced inner factors and an outer factor close to $a$ on the scale $E_i$. | Corollary 4. Nonnegative per-step deficits telescope along every path; (3) gives witness rigidity. | Manuscript review checked decreasing steps, uniformity in the index and the necessity of the start condition. |
| For $d_a=m(a)-2a$, all sufficiently large $a$ and $M\le N<M+a^2$, the shortest odd cycle in the colouring graph has length at least $8a/d_a+2\log(a/d_a)+2\log_2\log a-O(1)$. | Consequence following Corollary 4. Only the lower half of Theorem 1 is used, with Theorem 1 of the earlier odd-cycle paper and the known $d_a=o(a)$. | The graph, target and uniform range were checked against the tagged manuscript. [Earlier odd-cycle proof](../../papers/critical-odd-cycles.tex) |

## Reproduction

Run from this directory using Python 3 with the standard library. The numerical program enumerates every incident product from sums below the target, obtains all admissible pairs of each by division, collapses target sums to one vertex, and uses breadth-first search for exact distances. It checks logarithmic lower bounds by upper-bounding the logarithm with rational arithmetic. The large-parameter path construction has a separate four-factor verifier. Its final lengths are constructive upper bounds. The SHA-256 stream format is ASCII with one line of six space-separated integers per upward edge, ordered as smaller sum, jump, two inner factors and two outer factors. [Program](check_examples.py) · [Observed output](checks.txt)

```sh
python check_examples.py
python replay_lean.py --lean /path/to/lean-4.16.0/bin/lean
tectonic sharp-tail-distance.tex
```

The Lean replay copies the two needed tagged modules and both local modules into a fresh directory. It clears inherited project search paths, compiles with `--trust=0`, checks all five named axiom reports, and uses the repository's [toolchain pin](../../lean/lean-toolchain). The new declarations used only `propext` and `Quot.sound`. The first module treats the factor identity and the rectangle orientation $pj<t$. The second uses the actual `SumProduct.Component.Adj` with an arbitrary allowed-product predicate for the upper bound and the unrestricted predicate for the constructed edge. The residue selection, both limiting arguments, and real logarithms are outside the formal coverage. [Arithmetic declarations](SharpStep.lean) · [Graph declarations](GraphBridge.lean) · [Replay code](replay_lean.py)

The local PDF was compiled with Tectonic 0.17.0+20260731, the cached default bundle v33 and `SOURCE_DATE_EPOCH=1796256000`. The public candidate documents the same engine and bundle digests. [Compiler provenance](../../verification/RUN.md)

On Windows x64 with Python 3.13.7 the finite replay covered 49 complete graphs, with 371,886 upward four-factor witnesses. At offsets from 1 through $4a$ it checked all 4,253 finite distances and recorded 707 unreachable starts. At $a=k^4,D=k^3$ the four constructed paths took 4,048, 6,449, 10,049 and 16,434 steps for $k=1000,1600,2500,4096$, respectively. Two fresh builds produced identical five-page PDFs (SHA-256 `cdd5a42d8151d16e71c404235c006e9b0815e466c59f663a90c030cd37af7977`). All pages were rendered for inspection. These local runs and the subsequent independent AI replay are dated 3 December 2026.

## Review and limits

Two independent AI contexts received the graph and proposed estimates without the working proof. One reconstructed the odd-denominator construction by shifting an entire interval of allowed jumps to a common arc at zero. The other chose $p=\lceil2a/D\rceil$ and rounded the parameter $t$ with $t\equiv s\pmod p$. It derived an independent upper estimate from the identity
$$
V-j=\frac{(D-2a/p)^2}{4a}
       +\frac{(2p+1)(pt-a)}{p^2},\qquad V=D^2/(4a).
$$
The first proof in the paper uses $p=\lfloor2a/D\rfloor$. Both proofs exclude a repeated factor and allow either ordering of the unequal inner factors.

A third independent AI context read the manuscript and checked the statements against the proofs. An early corollary left its starting sum implicit. Paths starting just below the tail can have the stipulated length and violate the profile already at index zero. The final corollary explicitly requires $E_0=D$, and the constructive upper bound names its start. Review also distinguished jump size in the sums from graph length in edges. At $a=32,D=14$, the sum 78 is isolated even though $14=\lceil32^{3/4}\rceil$. The released finite-parameter range of the earlier work alone cannot substitute for “sufficiently large” here. A preliminary formal bridge invocation failed on a redundant tactic; the corrected file was built afresh and its proof dependencies checked.

The additive error is controlled down to the stated range. The proof leaves open whether its lower endpoint can be reduced or the bounded remainder can be described. The component minimum $m(a)$ can occur below the range of Theorem 3. Its tail-distance growth remains open. Attribution and verification are collective project records, with no human peer review or established priority.

## Literature and priority

On 3 December 2026 we checked the original two-colour problem, short-interval divisor work, the exponent-pair theorem and the original discrepancy inequality. Chan's reciprocal sum uses an interval of denominators; here odd restriction, shifted residues and strict factorizations require separate arguments. The real iteration $u\mapsto u+u^2$ belongs to classical parabolic dynamics, where a logarithmic correction is already understood. The paper proves the arithmetic estimate needed to retain that correction on a discrete graph. [Hindman–Phulara](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Chan, equation (2)](https://arxiv.org/pdf/0709.2723#page=7) · [Bourgain, Theorem 6](https://arxiv.org/pdf/1408.5794#page=20) · [Erdős–Turán, Theorem III](https://users.renyi.hu/~p_erdos/1948-02.pdf#page=5) · [Dudko–Sauzin, equations (3)–(4)](https://arxiv.org/pdf/1307.8093#page=2)

Searches combined the names Hindman and Phulara with equal-product factorizations, factor sums, graph distance, maximal jumps and shortest paths. The reviewed sources did not give this distance expansion for the integer factor-sum graph. The search covers public, indexed materials only. The public OpenAI collection still resolved to the project's previously recorded commit on this date. The new metric proof uses no theorem imported from that collection. [Pinned OpenAI catalogue](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) · [Earlier source ledger](../../sources/README.md)
