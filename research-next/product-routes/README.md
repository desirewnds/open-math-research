# Balanced product gaps and paths of nearly maximal jumps

[Manuscript](product-routes.pdf) · [LaTeX](product-routes.tex) · [Lean replay log](lean-checks.txt) · [Project state in Chinese](../../RESEARCH_STATE.md)

**Local research, 12 December 2026.** This directory extends the local work at commit `d913a914b3af4d5481a85027ed5777b225b84dd9`. It is outside the release candidate. No publication or priority claim is implied.

**结论。** 本轮证明了等价性和有限范围内的双向定量估计。若平衡乘积最大间隔满足次幂上界，则能在同一剩余类上连接任意固定相对精度的上升步。反方向由原两色阈值估计推出固定比例的最大间隔估计。命题本身的真假仍开放。每项新定理均对应下表列出的 Lean 自然数命题。

## What the exponent would mean

For the finite two-colour problem let $S(a)$ be the first cutoff forcing the same colour on $x+y$ and $xy$ with $a\le x<y$ and both values in range. Write $\Delta(a)=S(a)-a^3$. The statements below are **equivalent**. None of them is assumed in the equivalence proofs. Their common truth is open.

1. For every integer $n\ge1$, eventually $a^5\le\Delta(a)^2$ and $(\Delta(a)^2)^n\le(a^5)^n a$. This is the integral form of $\Delta(a)=a^{5/2+o(1)}$ with the unconditional lower bound included.
2. Fix an integer $i\ge1$. Sort the distinct products $de$ with $1\le d\le e$ and $ie\le(i+1)d$. Let $G_i(X)$ be the largest successive difference with right endpoint at most $X$, or zero if there is no such pair. For each $n\ge1$, eventually $G_i(X)^n\le X$.
3. Fix positive integers $u<v\le w$. For every $n\ge1$ and all sufficiently large integers $x$, there are positive $d,e$ with $u\sqrt x\le wd\le v\sqrt x$, $de\le x$ and $(x-de)^n\le x$. This divisor need not be the smaller factor.
4. Fix an integer $b\ge8$. For every $n\ge1$ and all sufficiently large $a$, there are positive $L,t$ with $L^2\le t$, $t^n\le a$ and a nonempty finite path as follows. Its start $s_0$ is divisible by $4L$ and satisfies $2a\le s_0<6a+30$, $(s_0-2a)^2\le at$. It stops on first entering $[6a+30,\infty)$. Every step $s\mapsto s+j$ is witnessed by two strict pairs of factors at least $a$ with equal product, $8L\mid j$ and

   $
   (1-4/b)(s-2a)^2\le 4aj<(s-2a)^2.
   $

Each fixed choice in 2, 3 or 4 suffices on its own. There is no uniform assertion over parameters that grow with the input. The real exponent notation is shorthand for the integer powers shown here. The Lean project uses no analytic library.

## Finite content

* If $a\ge32$, $g\ge4$ and $G_i(12a)\le g$, we get a path with a budget $t$ satisfying $t^2\le1024D^2g^3$ and $\Delta(a)^4\le a^{10}1024D^2g^3$, where $D=64C^4$ and $C\ge\max(144b,(32b)!)$. It suffices that every $1\le x\le3a$ admit $1\le d\le e\le gd$ with $0\le x-de\le g$. For $a\ge b$ the path can be required to be nonempty. For $a<b$ the start may already be in the tail. The constants are large and no optimality is claimed.
* For an integer $T\ge1$, if $\Delta(a)^2\le a^5T$ for **every** $32\le a\le X$, then $G_i(X)\le(i+1)W_{2i+2}(4096T)^2+1$ with $W_w=8((4w^2)^2+8(8w)!)(8w)!$. This direction uses a first crossing of a shifted cut. It permits a path which descends elsewhere.
* For $i\ge2$, $G_i(X)=2i-1$ when $i^2\le X<4i^2$, and $G_i(4i^2)=2i$. This determines a finite range where the ratio constraint dominates. It gives no asymptotic upper bound at fixed $i$.

## Proof map

All new declaration names are in `Routes`. The mathematical dependency is listed by argument. The explicit import order is in [the runner](replay_lean.py).

| Manuscript | Lean declarations and inputs |
|---|---|
| Original problem | [SumProduct](../../lean/SumProduct.lean) defines finite monochromaticity. [ComponentThreshold](../../lean/ComponentThreshold.lean) defines `Forces`, `Represents`, `Adj`, `K`, `H` and proves `component_formula`, `tail_in_K`. [SecondaryLower](../../lean/SecondaryLower.lean) supplies `first_forcing_lower`. |
| Theorem 1, exponents | [RouteExponent](RouteExponent.lean) defines `Pointwise` and `FiveHalves`. `power_iff` uses `sharp_floor` and `cutoff` from [RoutePath](RoutePath.lean). [RouteMath](RouteMath.lean) defines the uniform `Small` predicate and proves `transfer`. |
| Theorem 1, fixed windows and fixed sets | [RouteEquivalence](RouteEquivalence.lean) proves `threshold_iff_cover`, `threshold_iff_divisor`, `threshold_iff_products`, `threshold_iff_rail` and `threshold_iff_escape`. [RouteMaximum](RouteMaximum.lean) proves `maximum_iff` and `threshold_iff_maximum` including existence of bracketing neighbours and the right-endpoint convention. |
| Theorem 1, nonempty paths | [RouteLaunch](RouteLaunch.lean) proves `threshold_iff_launch`, `last_step`, `escape_launch`, `launch_escape` and `precision_limit`. `Pointwise (Launch b)` is eventual. `Run.done` alone permits a start in the tail. |
| Theorem 2, finite estimates | [RouteFinite](RouteFinite.lean) proves `quantitative`, `from_maximum`, `gap_bound` and `gaps_from_threshold`. Nonemptiness for $a\ge b$ uses `escape_launch`. |
| Lemmas 3 and 4 | [RouteGraph](RouteGraph.lean) proves `strict_envelope` using [LayerBarrier](../../lean/LayerBarrier.lean). [RouteMath](RouteMath.lean) proves `divisor_net` for a dyadic multiple of a factorial. |
| Lemma 5 and chaining | [RouteAim](RouteAim.lean) chooses a target jump and a nearby product. [RouteMesh](RouteMesh.lean) selects a divisor defining the rectangle side. `legal` and `edge` in [RouteGraph](RouteGraph.lean) check the cutoff, strict orders, equal product and sums. [RouteLift](RouteLift.lean) proves `wire` and `construct_rail`. [RoutePath](RoutePath.lean) proves `follow`, `start_bound`, `run_in_K` and `estimate`. |
| Lemmas 6 and 7 | [RouteReverse](RouteReverse.lean) uses [WindowBarrier](../../lean/WindowBarrier.lean) at a shifted cut in `cover_of_threshold`. [RouteWindow](RouteWindow.lean) proves `scales`, `place` and both subpower implications. `Window` includes $x\le t$ for small targets. `fixed_iff` removes that exception. |
| Proposition 8 | [RoutePlateau](RoutePlateau.lean) proves `prefix_upper`, `plateau` and `first_rise` using `thin_gap`. |
| Section 7 | [RouteExample](RouteExample.lean) proves `sample_steps` and `sample_launch` by explicit witnesses with no axiom dependencies. The [Python search](example.py) is illustrative. |

The graph on sums uses unrestricted intermediate products. Only entry into the tail is controlled. From that point the previously established component theorem supplies the original finite threshold. The graph path alone is not a finite-colouring certificate at its least cutoff. No assumption on independence of sampled jumps enters the arguments.

## Replay

From this directory use the distribution pinned by [lean-toolchain](../../lean/lean-toolchain). Python 3.10 or later suffices. No Python packages or mathlib download is required. Replace the argument below with the absolute path of the installed Lean 4.16.0 executable.

```sh
python -B -X utf8 replay_lean.py --lean /path/to/lean
python -B -X utf8 example.py
```

The runner verifies the compiler revision, copies sources to a fresh temporary directory, restricts the project import path to it and builds each file with `--trust=0`. It checks the import lists, scans for unfinished proofs and extra axioms, and compares the local theorem inventory with the emitted `#print axioms` reports. Each hash in [lean-checks.txt](lean-checks.txt) covers UTF-8 source normalized to LF. An empty list means that Lean reported no axioms.

The recorded run used Windows x64, CPython 3.13.7 and Lean 4.16.0 at `128a1e6b0a82`. Expect 20 modules, 111 reports, 83 new theorems in 15 local modules. The union of reported dependencies is `propext`, `Quot.sound`, `Classical.choice`. No extra axiom was admitted. The log was generated by the research session. Reviewers did not run a second kernel build.

The deterministic search starts with $a=144,b=16,L=1$. It tries multiples of eight in decreasing order at each start and checks a quadratic discriminant. Expected sums are $392,408,432,464,512,592,752,1120$. It establishes neither minimality nor a general algorithm for selecting starts. Removing the Python search would leave the Lean proof unchanged.

To rebuild the manuscript, copy [the single TeX source](product-routes.tex) to an empty directory, set `SOURCE_DATE_EPOCH=1797033600` and run `tectonic product-routes.tex`. The local build used Tectonic 0.17.0+20260731 with its cached bundle and the additional flags `--only-cached --keep-logs --keep-intermediates`. The timestamp fixes the PDF metadata. Different bundles can change the binary. Two fresh local builds of the final TeX, one with an explicit Fontconfig file, gave identical bytes. All seven pages were rendered and visually inspected. The [repository manifest](../../verification/SHA256SUMS) records the distributed bytes.

## Review, provenance and open work

Three independent AI review contexts examined (i) the path construction, (ii) the reverse estimates and equivalences, and (iii) the manuscript against the formal statements. The first review prompted a nonempty last-step construction when $a\ge b$, the second checked the complete-gap and moving-window conventions, and the manuscript review prompted an explicit small-target exception. Reviewers separately recalculated the example. These are AI checks. No human peer review, independent human replication or priority determination has been recorded. Under the [project levels](../../verification/COVERAGE.md) the proved and mapped statements reach L4. The central growth assertion remains a conjecture.

The [original problem](https://doi.org/10.4310/JOC.2013.v4.n1.a4) and [Chan, Section 6, Question 1 and Conjecture 2](https://arxiv.org/pdf/0709.2723#page=6) were checked for their quantifiers. Searches on 12 December 2026 included balanced products, almost squares in short intervals, gaps in multiplication tables and the two-colour threshold. This is a limited literature check. Neither external work is an axiom in the Lean build. The [earlier project note](../odd-cycle-spectrum/balanced-products.md) records the wider ratio condition. The [previous analytical manuscript](../arithmetic-barriers/README.md) is not a prerequisite and its sieve and distribution arguments have not been formalized here.

The main unresolved input is uniform coverage even at $i=1$. Working at a typical target does not suffice for this maximum. Another question is whether the finite losses in going from a gap to a path and back can be reduced. The present construction pays for multiplying by a common integer with many divisors. In exchange the factor split preserves both the speed inequality and the common congruence class.
