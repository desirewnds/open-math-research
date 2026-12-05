# Independent review of the critical odd-cycle manuscript

Reviewed 2 December 2026. The theorem holds for the finite ordinary graph throughout the stated windows. For $a\ge32$, the forced segment at $M=S(a)$ and the description by bipartite paths are exact. For sufficiently large $a$, the error in the odd-girth formula is bounded independently of the integer $N$ throughout $M\le N<M+a^2$. I found no outstanding mathematical correction to the reviewed text. This is an independent AI review. The stated level of formal verification agrees with the kernel declarations.

| Source | Reviewed SHA-256 |
| --- | --- |
| [Final manuscript](../history/reviewed/papers/critical-odd-cycles.tex) | 3b19bf451683f0bb449cca087ac6e64e5bf55c0f891f8749dda2384cfb319ba4 |
| [Exact threshold companion](../history/reviewed/papers/sum-product.tex) | cc5489241ac12d5b6d7f8b70726f46fee8406663aa36dd484f95e320af1b71a3 |
| [Distance companion](../history/reviewed/papers/upward-paths.tex) | 755f1e6d1d7330199c7fec3401e342177fe4660194aca0d197f693b5e07761fa |
| [Independent finite checker](../experiments/verify_critical_windows.py) | 8c91d9b0ed9efef4104cb9e8f166090d98605f94eac9473d79f283fb78ac87b4 |
| [Recorded finite runs](../experiments/critical-window-verification.log) | f047dfd0c6998ab08083e2eee251ec89a7aa4a125457698eb90766ba6f5a413a |

## The finite graph, colouring and active branches

For $a\ge32$, each allowed product strictly exceeds its sum. The two endpoints of an ordinary edge therefore determine which is the product and, by the quadratic equation, determine the unique factor pair $x<y$. The finite graph is bipartite exactly when a colouring of $[1,N]$ avoids the original pattern. The cited component theorem supplies $H=6a+30$, $a+\lfloor2\sqrt a\rfloor\le k=m-a-1\le H-a-1$, and the first non-bipartite cutoff $M=a^2k$. Hindman and Phulara’s Theorem 3.3 already uses common products of two different factorizations. Their original Table 3 prints 210675 and 215784 at 53 and 54. The present table uses the corrected 219102 and 224532 and cites their provenance. [Hindman and Phulara](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Component theorem and corrected endpoints](../history/reviewed/papers/sum-product.tex)

Any product $P$ is at least $a(a+1)\ge H$. In the specified colouring a monochromatic edge must start at a sum $s\in K$ and have $P$ active as a sum. From $P\ge a(s-a)$ and $N\ge a(P-a)$ one obtains $N\ge a^2(s-a-1)$. Since $s\ge m$ and $N<M+a^2$, this forces $s=m$. Its admissible factors give the strictly increasing list $P_i=v+i(D-i)$, $0\le i<D/2$. The first admissible product with sum $P_i$ is $R_i=a(P_i-a)=M+a\,i(D-i)$. This proves the conflict list in both directions, including the inclusive activation at $N=R_i$.

Every other putative representation of an active $P_i$ as a product would have sum in $K$ and yield another monochromatic edge at that product, whose sum must again equal $m$. As a sum, $P_i$ has a gap of at least $P_i-2a-1>a^2$ beyond $R_i$. Consequently its only neighbours are $m$ and $R_i$. Since $i(D-i)<a$ for active indices, $m<P_i<v+a<M\le R_j$ for all active $i,j$, and the $R_i$ are distinct. In the smaller window the first positive $i(D-i)$ is $D-1$, so only $i=0$ is active.

A simple odd cycle must use an odd number of the monochromatic edges. They are all incident with $m$, so it uses exactly one. Visiting a second active $P_j$ would require its edge to $m$ as well. Removing the unique two-edge segment leaves a simple path in the graph $B_N$ with *all* active middle vertices removed. Conversely $m$ and $R_i$ have opposite canonical colours in $B_N$. Every simple path between them therefore produces one odd cycle. Orienting the residual path from $m$ counts each cycle once up to rotation and reversal. An unreachable $R_i$ contributes zero.

## The minimum cut

Fix the colour of $m$ by a global swap. An edge of $B_N$ is monochromatic exactly when its endpoints have different flip indicators relative to the canonical colouring. If $R_i$ is flipped, both edges through $P_i$ can be proper. If $R_i$ is unflipped, the minimum cost at this middle vertex is one. These independent choices yield exactly the capacity of the cut in the augmented graph, with $m$ on the unflipped side and the new terminal on the flipped side. Integral unit flows give edge-disjoint paths to distinct $R_i$. Conversely, edge-disjoint odd cycles use distinct branches and give such a path family. For a directed realization of an undirected network one cancels opposed uses of each original edge before decomposing the integral flow. This proves the claimed equality for monochromatic factor pairs and the odd-cycle packing number. [Ford and Fulkerson, original max-flow min-cut theorem](https://doi.org/10.4153/CJM-1956-045-5)

## Why a path cannot avoid either contribution to the length

The residual path begins at $m\in K$ and ends at some $R_i\ge M$. For $H<Q=2\sqrt M<a(a+1)$, a current sum $s<Q$ cannot be a product. Its next product $P\le s^2/4<M$ cannot be the endpoint. If $P$ were itself active, this edge from $K$ would be monochromatic and could not lie on the residual path. Thus the next vertex must be another sum of $P$, again in $K$. This proves alternation up to the first sum at least $Q$. In particular the overlap of sums and products elsewhere in the finite graph gives no shortcut.

The first sum at least $H$ costs at least $L$ projected edges, with both directions allowed. Its size is at most $a+H^2/(4a)\le14a$ for large $a$, including a possible overshoot. Each further move has $s'/a\le1+(s/a)^2/4\le(s/a)^2$. Thus $j$ further projected moves give at most $a14^{2^j}$, while the target bound requires at least $2a^{3/2}$. This costs $\log_2\log a-O(1)$ moves in addition to the first $L$. Each projected move consumes two ordinary edges. The estimates use $M$ and $a$ alone over the full interval for $N$.

## Construction at the upper endpoint of a path

A shortest unrestricted path to the first sum above or at $H$ has every prior sum below $H$. Its witnessing products are at most $H^2/4<M$ for large $a$, so it lifts within $\Gamma_{a,M}$. The factor pair $(k,a^2)$ is admissible and has sum $z=a^2+k$ and product $M$.

For $256a<w\le z$, $q=\lfloor\sqrt{w/a}/2\rfloor$ satisfies $\sqrt{w/a}/3\le q\le\sqrt{w/a}/2$ and $q\ge8$. Choosing $t\equiv w\bmod q$ with $a\le t<a+q$ gives $u=(w-t)/q>qt$, since $(q^2+1)t\le w/2+2a<w$. Both factor pairs are strict. Their shared product is less than $M$: subtracting the coarse upper bound $(a+\sqrt a)(a^2+6a)$ from the lower bound $a^2(a+2\sqrt a-1)$ gives $a^{5/2}-7a^2-6a^{3/2}>0$ for large $a$. The new sum is between $H$ and $4\sqrt{aw}<w$. Scaling by $16a$ justifies the stated number of square-root iterations. The parity choice for $q=2$ gives $(w+3t)/2$ in $[H,0.7w]$ while $w>14a$ and preserves strict factors and the product cutoff.

For the last two moves the congruences select a single class modulo 24. The minimum possible $x,y,i,j$ using the printed endpoints is bounded below by $3.2a/3$, $3.1a/3$, $9.1a/8$ and $11.8a/8$, respectively. Omitting $s,t$ avoids equal adjacent sums. The other four exclusions are precisely the possible equal-factor cases of the $2$- and $3$-swaps. For large $a$ the interval of length $0.3a$ contains more than six representatives and each product is at most $49a^2<M$. The lifted path closes using $z,M,v,m$. Repetitions in the resulting odd walk only improve the bound when it is reduced to a simple odd cycle.

The companion’s reciprocal estimate $L\ge3a/D$ follows from the proof of its distance corollary for every $D\le a$, even when $m$ is below the corollary’s range for the two-sided estimate. For the polynomial upper bound, choose $B\ge D$ as in the final manuscript. The distinct vertices prior to first crossing $2a+B$ lie in $[m,2a+B)$. The crossing offset is between $B$ and $B+B^2/(4a)=o(a)$, so the companion’s constructive distance estimate applies there. This proves $L\ll B+a/B$ and the stated powers. The exact order of $L$ at $m$ remains open. Green and Sawhney’s Theorem 1.1 treats variable colour count with the fixed condition $x>y>2$, as the context paragraph says. [Distance companion](../history/reviewed/papers/upward-paths.tex) · [Green and Sawhney, Theorem 1.1](https://arxiv.org/pdf/2511.09365#page=1)

## Independent finite checks

I collapsed sums at $H$ only after enumerating all products up to $(H-1)^2/4$ that could meet a smaller sum. Breadth-first search gave both $m$ and $L$. Independently, I enumerated the ordinary graph by its factor sums and inserted edges in increasing product order with a parity union-find structure to locate the first non-bipartite cutoff. In the parity double cover, a shortest odd closed walk rooted at this new vertex is an oriented shortest odd cycle. Dividing the count by two gives the number of cycles. For the expanded windows I also checked all residual components for bipartiteness and each active middle for degree two. The parity-cover counts agreed with the independent sums of the shortest residual path counts. The recorded program uses Python integers. [Checker](../experiments/verify_critical_windows.py) · [Replay output](../experiments/critical-window-verification.log)

| $a$ | $m$ | $S(a)$ | $L$ | Odd girth at $S(a)$ | Shortest cycles |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 82 | 50176 | 11 | 27 | 36 |
| 37 | 97 | 80771 | 10 | 27 | 13576 |
| 53 | 132 | 219102 | 12 | 31 | 3173640 |
| 54 | 132 | 224532 | 12 | 31 | 9035860 |

A separate implementation also reproduced the girths and counts of all 13 threshold rows in the supplied CSV, including $a=64$. At $a=53$, $220427=53\cdot4159$ and trial division through 64 shows that 4159 is prime. The new terminal is isolated after removing its middle vertex. At $a=54$, the first new branch gives 2,766,280 residual paths of length 29. The total number of shortest cycles becomes 11,802,140. The checker verifies a 31-cycle avoiding the original middle 4212 by recovering integer factor roots on each edge. [Threshold data](../experiments/critical-cycles.csv)

At $a=37$ the first extra cutoff is 81585. The minimum number of monochromatic pairs rises from one to two and the girth drops from 27 to 25. There are 168 shortest paths of length 23 to the new terminal. The following independent certificate contains two edge-disjoint simple odd cycles at 81585, with an implied edge from the last entry back to the first. I checked every edge using a positive square discriminant, its parity, the minimum factor 37, and the cutoff. The two active branches also give a colouring with exactly two monochromatic edges.

~~~text
97, 2280, 98, 2400, 100, 2496, 103, 2622, 107, 2850, 113, 3192, 122,
3552, 133, 4366, 155, 5994, 199, 9250, 287, 20520, 578, 81585, 2242

97, 2340, 99, 2394, 101, 2508, 104, 2640, 106, 2808, 111, 3078, 119,
3534, 131, 4218, 149, 5550, 187, 8362, 263, 16872, 493, 58212,
1428, 80771, 2220
~~~

## Lean replay and evidence boundaries

I independently recompiled both modules with the official Lean 4.16.0 kernel at trust level zero. For the projection replay I first compiled the imported `PathDistance.olean` in a fresh temporary directory. Both final invocations exited with code zero.

- [CriticalCore](../lean/CriticalCore.lean), SHA-256 `63ea8ea6eb3afd77ecd4d4cfac53486bfd6833a59e132088ea95a539aa969c92`, verifies the finite canonical colour criterion and the two neighbours of every active middle in the full first window.
- [GirthProjection](../lean/GirthProjection.lean), SHA-256 `506a544afb971ad9f01670521d2b93e4bfbb4c811c516a1db3d8168441ad36b3`, projects a properly coloured finite walk. Its integer theorem gives $2(L+j)\le n$ and $B\le a\,49^{2^j}$. One may take $B=\lceil2\sqrt M\rceil$ and terminal $R_i\ge M$. The constant 49 suffices for the same logarithmic lower bound as the sharper 14 in the manuscript.
- The printed axiom lists are subsets of `propext`, `Classical.choice` and `Quot.sound`. The real logarithmic conversion, both constructive descents, the CRT path, the cycle correspondence and the cut/packing equality were checked as written mathematical arguments. The finite examples give exact integer evidence at the stated cutoffs. No claim of priority or human peer review follows from these checks.
