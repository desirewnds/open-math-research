# Direct upward edges and the least sum in the tail component

Let $E_a$ be the graph of sums in which two different sums are adjacent if
their strictly increasing factor pairs have the same product and both smaller
factors are at least $a$. Define $F(a)$ as the least integer $s\ge2a+1$
such that **every** integer $z\ge s$ has an edge to a larger sum. Write
$m(a)$ for the smallest member of the component containing all sufficiently
large sums. The interval $[F(a),\infty)$ is in that component, since following
upward edges eventually reaches the known connected tail.
For the small comparison cases $4\le a<32$, the graph contains every
edge of $G_{32}$, so the same argument applies above the tail of $G_{32}$.

## A finite endpoint for the calculation

Choose $p\ge1$, put $h=\lceil a/p\rceil$, and assume $h\ge p(2p+2)$. Then

$$
F(a)\le (2p+1)(h+p-1)+1.
$$

Given any $s$ at least this large, choose $h\le t\le h+p-1$ with
$t\equiv s\pmod p$. Then $s-(2p+1)t$ is a positive multiple $pv$ of
$p$. The two factorizations are

$$
\big((p+1)t,\ p(t+v)\big),\qquad
\big(pt,\ (p+1)(t+v)\big).
$$

Their sums are $s$ and $s+v$, and $pt\ge a$. The only equality within a
pair is possible when $pv=t$. In that case replace $(t,v)$ by
$(t+p,v-2p-1)$. The new $v$ is positive since $t/p\ge2p+2$, and the
new inner pair is strict. The outer pair is strict throughout.

The program minimizes this cutoff over the eligible $p$. For $s$ below the
cutoff, varying $v$ at fixed $p,t$ certifies an arithmetic progression of
sums with an upward edge. It omits the single degenerate case. The sieved
tail offset in the CSV gives the start of the resulting certified tail,
relative to $2a$.

## Exhaustive part

Every increasing edge has outer factors $pt,(p+u)(t+v)$ and inner factors
$(p+u)t,p(t+v)$, where $p,t,u,v$ are positive and $pt\ge a$. To obtain
this representation, factor the gcd from the smallest outer factor and either
inner factor, then use product equality for the two remaining factors.
Transposing the rectangle gives $u\le v$. If needed, divide $p,u$ by
their gcd and multiply $t,v$ by the same gcd. This preserves $u\le v$.
At smaller sum $2a+d$ the jump is $j=uv$, and

$$
d=2(pt-a)+pv+tu \ge pv+tu\ge2\sqrt{a j}.
$$

Thus at offsets $d\le W$ it suffices to loop through $uv\le W^2/(4a)$,
$au/W\le p\le W/v$ and
$\lceil a/p\rceil\le t\le(2a+W-pv)/(2p+u)$.
Checking $pv\ne tu$ enforces strictness. The first offset above the last
unmarked source is exactly $F(a)-2a$. For $m(a)$, union the endpoints of
every edge and identify all sums in the certified tail. Every edge touching
a smaller sum is covered by the finite loops. All identifications in the tail
are justified by its connectivity in the full graph. Thus the least member
of the resulting tail component yields the exact $m(a)$.

## Recorded checks

| $a$ | $F(a)-2a$ | $m(a)-2a$ | $(S(a)-a^3)/a^2$ |
|---:|---:|---:|---:|
| $10^6$ | 6,556 | 5,189 | 5,188 |
| $10^8$ | 81,628 | 59,837 | 59,836 |
| $10^9$ | 269,109 | 193,517 | 193,516 |
| $10^{10}$ | 1,037,134 | 690,803 | 690,802 |

The last column uses the established component formula for $a\ge32$.
At $a=10^{10}$ the previously reported empty cut at offset 690,802 gives
the exact threshold. At offset 1,037,134 the factor pairs
$(10\,000\,506\,582,10\,000\,530\,552)$ and
$(10\,000\,008\,524,10\,001\,028\,636)$ give an upward jump of 26.
The preceding sum has no upward edge.

For $a=10^{10}$ there is also a one-path certificate for the upper bound on
$m(a)$. It starts at $20\,000\,690\,803$ and reaches an explicit infinite
progression in $70\,938$ strictly increasing edges. The verifier reads the
four actual factors per step. The generation and verification commands,
endpoint and SHA-256 are in the [certificate transcript](explicit-tail-path.log).
The [generator and streaming verifier](explicit_tail_path.py) reproduce the
path without storing the full list.

For the independent boundary check let $s$ be the smaller sum and $t,w$
the inner and outer factor differences. Every possible jump satisfies
$(w-t)(w+t)=j(2s+j)$. Divisor enumeration recovers both pairs and checks
parity, strictness and their lower factor bounds. Directly,
$a(s+j-a)\le xy\le s^2/4$ implies $j\le(s-2a)^2/(4a)$. The check uses
this bound and tests the last missing upward edge and the next source for
each row. A second independent calculation groups all products that can touch
the finite window and compares both $F$ and $m$ for every $4\le a\le256$.

Run from the experiments directory. The CSV contains exact integer values.
The recorded run completed all 253 independent product comparisons and the
17 pairs of boundary checks in 20.41 seconds. These calculations and the
finite cutoff argument have been checked with integer arithmetic in Python.

~~~text
python upward_thresholds.py --check-through 256 --check-last 32 53 54 128 256 1024 4096 16384 65536 262144 1000000 1048576 10000000 16777216 100000000 1000000000 10000000000
~~~
