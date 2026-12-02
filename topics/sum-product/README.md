# The Hindman–Phulara threshold

Hindman and Phulara write $SP_2(a,2)$. Here $S(a)$ is the same finite two-colour threshold. For each pair of integers $a\le x<y$ with $x+y,xy\le N$, the ordinary graph $\Gamma_{a,N}$ has the edge $\{x+y,xy\}$. The unrestricted graph $E_a$ has all positive integers as vertices, retaining isolated vertices. It joins two distinct sums when they have a common admissible product. Some manuscripts call the latter $G_a$. Interchanging the graphs changes both distance and edge length. [Original definition](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Paper and notation](../../papers/sum-product.pdf)

| Symbol | Meaning |
| --- | --- |
| $H$ | $6a+30$, a sufficient start of the connected tail for $a\ge32$ |
| $m(a)$ | The least vertex of the component containing $[H,\infty)$ |
| $F(a)$ | Least sum from which **every** integer sum has an edge to a strictly larger sum |
| $L_a(s)$ | Fewest unrestricted equal-product steps from $s$ to $[H,\infty)$ |
| $M$, $D$, $k$ | $M=S(a)$, $D=m(a)-2a$, $k=m(a)-a-1$ |
| $\operatorname{og}$ | Number of ordinary graph edges in a shortest simple odd cycle |

The arithmetic graph supplies the exact threshold. A separate cut-colouring argument gives the uniform lower bound on its growth. Short-divisor estimates give paths to the tail and an upper bound. The odd-cycle theorem combines the exact threshold with the distance geometry. For adjacent parameters, deleting witnesses at the minimum factor connects the partition problem to the prime factors of $a$. [Register with paper locations and dependencies](../../RESULTS.md)

## Open questions

1. What is the order of $S(a)-a^3$? Growth faster than $a^{5/2}$ is known, even along every sequence tending to infinity. The estimate $O_\varepsilon(a^{5/2+\varepsilon})$ for every fixed $\varepsilon>0$ is conditional on the specified case of Chan’s short-divisor conjecture.
2. How far is the *first* vertex $m(a)$ from the tail? The two-sided estimate $L_a(2a+D)\asymp a/D$ requires a lower bound on $D$ which need not hold at $m(a)$. The odd-girth theorem identifies why this distance matters.
3. Does the set of parameters preserving the entire component partition have a natural density? Are jumps of $m(a)$ unbounded? The proven lower density and the positive lower density of four-parameter plateaux leave both questions open.

The exact finite computation extends to large individual $a$ without settling these asymptotics. For example the exact excess at $a=10^{10}$ is $690802a^2$, certified by an empty cut and a 70,938-step factorization path into an explicit infinite progression. [Reproducible path](../../experiments/explicit-tail-path.log) · [Sources and priority](../../sources/README.md) · [Chronological notebook in Chinese](../../RESEARCH_STATE.md)
