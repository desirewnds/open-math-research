# Jump sizes and plateau lengths of the minimum crossing sum

Fix a nonsquare integer $b\ge2$ and an integer $c\ge0$. At parameter $a$, the minimum $B(a)$ is the least integer $s=x+y<(b+1)a+c$ for which there are integer factorizations $xy=UV$ with $a\le x<y$, $a\le U<V$ and $U+V\ge(b+1)a+c$. Put

$$
R(a)=2\sqrt{a(ba+c)},\qquad \Delta(a)=B(a)-R(a),\qquad m=2\sqrt b.
$$

On its eventual finite range, $B$ is nondecreasing. For an integer $X$ tending to infinity write $h=X^{1/5}(\log X)^{-2/5}$ and $\mathcal J_X=\{X\le D<2X:B(D+1)>B(D)\}$. At a jump $D$, let $L_D$ be the full number of consecutive integers ending at $D$ with value $B(D)$, let $Q_D=B(D+1)-B(D)$, and put $g_D=\Delta(D)$. All counts below are over integers. Constants may depend on $b,c$ and, in a moment estimate, on its fixed order $p$.

## Global variation

For either $Y_D=L_D$ or $Y_D=Q_D$, uniformly for real $t\ge1$,

$$
\sum_{\substack{D\in\mathcal J_X\\Y_D\ge th}}Y_D\ll X t^{-5/2},\qquad
\#\{D\in\mathcal J_X:Y_D\ge th\}\ll (X/h)t^{-7/2}.
$$

There are constants $0<d<K<\infty$ for which $\#\{D\in\mathcal J_X:d h\le Y_D\le K h\}\asymp X/h$. This holds separately for the two choices of $Y_D$. For each $1\le p<7/2$,

$$
\sum_{D\in\mathcal J_X}Y_D^p\asymp X h^{p-1}.
$$

At $p=1$ the two leading constants are explicit. The sums of $L_D$ and $Q_D$ equal $X+O(X^{1/5})$ and $mX+O(X^{1/5})$, respectively.

### Inputs and endpoints

The proof uses three results available at research revision `126b542`.

- For sufficiently large $a$, $0<\Delta(a)\ll a^{1/5}$. The record identity for $B$ gives its eventual monotonicity. [Arithmetic boundaries, Theorem 1](../linear-tail/linear-tail.tex) and [Witness lifetimes, equation (12)](witness-lifetimes.tex)
- For uniform $a\in[Z,2Z)$ and $W_0\le W\le Z^{1/5}$, the upper bound for $\Pr(\Delta(a)>W)$ is a constant times $\sqrt Z/(W^{5/2}\log(2W))+W^{-1/2}$. The estimate is uniform in $W$. [Crossing scale, Theorem 1](../crossing-scale/crossing-scale.tex)
- The number $N_X=|\mathcal J_X|$ is $O(X^{4/5}\log X)$. For each fixed $A>0$, the number of jumps with $g_D\le Ah$ is $O_A(X/h)$. Indeed a minimizing witness at a strict jump has last outer parameter $D$. The terminal-pair count with width $h\to\infty$, $h=o(\sqrt X)$, is $O_A(\sqrt X h^{3/2}\log(Xh))=O_A(X/h)$. [Witness lifetimes, Theorems 2 and 4](witness-lifetimes.tex)

For real $x\asymp X$, differentiation gives $R'(x)=m+O(X^{-2})$ and $R'(x)\ge m$. If a plateau has first integer $a_0$ and last integer $D$, then $m(D-a_0)\le R(D)-R(a_0)<\Delta(a_0)$. Every plateau meeting $[X,2X)$ therefore has length $O(X^{1/5})$ and lies in $[\lceil X/2\rceil,3X)$ for large $X$. Finite initial values are immaterial since $B(a)\ge R(a)\to\infty$. The full plateaus ending at jumps in the block cover $X+O(X^{1/5})$ integer sites. Only the plateaus meeting its two ends can contribute to this error. Also

$$
\sum_{D\in\mathcal J_X}Q_D=B(2X)-B(X)=mX+O(X^{1/5}).
$$

These observations give both assertions at $p=1$.

### Sampling by parameter and by integer level

Choose a fixed integer $a_*$ on the eventual finite, nondecreasing range of $B$. For $s\ge B(a_*)$ put $F(s)=\max\{a\ge a_*:B(a)\le s\}$ and $G(s)=s-R(F(s))$. The levels $B(X)\le s<B(2X)$ split into the disjoint integer intervals $[B(D),B(D+1))$ for $D\in\mathcal J_X$. On each such interval $F(s)=D$.

Let $\Pr_{\rm lev}$ sample these levels uniformly, and let $\Pr_X$ sample $X\le a<2X$ uniformly. Their excess distributions satisfy

$$
\sup_{u\in\mathbb R}\left|\Pr_{\rm lev}(G(s)>u)-\Pr_X(\Delta(a)>u)\right|
\ll X^{-1/5}\log X. \tag{1}
$$

To see this, fix $u$ and write $P(x)=(x-u)_+$, $q_a=B(a+1)-B(a)$ and $r_a=R(a+1)-R(a)$. The length above $u$ of the upward interval from $\Delta(a)$ to $\Delta(a)+q_a$ is $U_a=P(\Delta(a)+q_a)-P(\Delta(a))$. The integer level count differs from $\sum_{X\le a<2X}U_a$ by at most $N_X$, since each nonempty interval incurs at most one rounding error. The subsequent downward interval has length above $u$ equal to $H_a=P(\Delta(a)+q_a)-P(\Delta(a+1))$. Telescoping gives

$$
\sum_{X\le a<2X}(U_a-H_a)=P(\Delta(2X))-P(\Delta(X))=O(X^{1/5})
$$

uniformly in $u$, by the Lipschitz bound for $P$. On each block of constant $B(a+1)$ the downward intervals are consecutive. At most one straddles $u$ in the convention $\Delta(a+1)\le u<\Delta(a)+q_a$. Thus replacing all $H_a$ by $r_a\mathbf1_{\Delta(a+1)>u}$ costs $O(N_X+1)$. Replacing $r_a$ by $m$ costs $O(X^{-1})$, and shifting the index by one costs $O(1)$. Divide the two counts by their respective sample sizes $B(2X)-B(X)=mX+O(X^{1/5})$ and $X$ to obtain (1).

### Uniform tails and moments

Write $h_Z=Z^{1/5}(\log Z)^{-2/5}$. In the upstream tail estimate, $h_Z\le W\le Z^{1/5}$ implies $\log(2W)\asymp\log Z$ and $W^2/h_Z^{5/2}\le Z^{-1/10}\log Z$. Both terms are therefore $O((h_Z/W)^{5/2})$. For $Z^{1/5}<W\le C Z^{1/5}$ use monotonicity and the estimate at $Z^{1/5}$, allowing a constant depending on $C$. The deterministic bound for $\Delta$ makes the tail empty above a fixed such $C Z^{1/5}$. Consequently $\Pr_Z(\Delta>t h_Z)\ll t^{-5/2}$ uniformly for all $t\ge1$.

This also bounds by $O(Xt^{-5/2})$ the number of sites with $\Delta>t h$ in $[\lceil X/2\rceil,3X)$. Use the three dyadic blocks starting at $\lceil X/2\rceil$, $X$ and $2X$. Their $h_Z$ are comparable to $h$, and bounded $t$ are covered by the trivial estimate. The vertical analogue $\Pr_{\rm lev}(G>th)\ll t^{-5/2}$ follows from (1). Indeed $G(s)<\Delta(D+1)+r_D\ll X^{1/5}$ when $F(s)=D$. Throughout the possible range $1\le t\ll(\log X)^{2/5}$ the error in (1) is $o(1/\log X)=o(t^{-5/2})$ uniformly.

If $L_D\ge th$, at least $\lfloor L_D/2\rfloor$ sites of its full plateau have $D-a\ge L_D/2$, hence $\Delta(a)=g_D+R(D)-R(a)>m L_D/2$. These sites lie in the enlarged block, and different plateaus are disjoint. If $Q_D\ge th$, at least $\lfloor Q_D/2\rfloor$ of its levels have $s-B(D)\ge Q_D/2$, hence $G(s)>Q_D/2$. The two tail bounds give the claimed estimates for the sums of $Y_D$, and division by $th$ gives the counts. Fixed threshold factors such as $1/2$ only change the constant.

To obtain abundance, choose a fixed large $A$. The jumps with $g_D>Ah$ carry $O(X A^{-5/2})$ total $Y_D$ for either choice. Every site on such a plateau has $\Delta>Ah$, and every level of its jump has $G>Ah$. There are $O_A(X/h)$ remaining jumps. Among those, all with $Y_D<dh$ together carry $O_A(dX)$. All jumps with $Y_D>Kh$ carry $O(XK^{-5/2})$ by the proved tails. Choose first $A$, then $d>0$ small and $K$ large. The first-moment formulas imply that the jumps with $d h\le Y_D\le K h$ carry $\gg X$ in total. Their count is consequently $\asymp X/h$.

These jumps give the lower moment bound. For $p>1$, terms below $h$ contribute at most $h^{p-1}\sum_DY_D$. In the range $2^j h\le Y_D<2^{j+1}h$, $j\ge0$, the weighted tail bounds the contribution by $O_p(Xh^{p-1}2^{j(p-7/2)})$. Summation proves the assertion for $p<7/2$.

## Counting jumps up to a terminal gap

Uniformly for $1\le W\le h$,

$$
\#\{D\in\mathcal J_X:g_D\le W\}\asymp \sqrt X\,W^{3/2}\log X. \tag{2}
$$

For the upper bound, write a maximizing outside pair for a terminal witness as $U=D+r$, $V=bD+k$. The window forces $|r|,|k|\ll W$. At least one of the constraints defining the last parameter must fail at $D+1$, so $r=0$ or $0\le r+k-c\le b$. This leaves $O(W)$ first labels. For each label, the short-denominator argument supplies a reduced inner-to-outer ratio $q/p$ satisfying $p\ll\sqrt X$ and $|q/p-\sqrt b|\ll\sqrt{W/X}$. On a nonempty dyadic range $P\le p<2P$, there are $O(P^2\sqrt{W/X})$ slopes by spacing and $|q^2-bp^2|\ge1$. The conditions $p\mid D+r$ and $q\mid bD+k$ give at most one progression of period $pq/(q,b)\asymp P^2$, hence $O(X/P^2)$ sites per slope. The label, slope and site determine the numerical witness. Summing over the labels and denominator ranges bounds all terminal witnesses as required. [Crossing scale, §2](../crossing-scale/crossing-scale.tex) and [Witness lifetimes, Lemma 1](witness-lifetimes.tex)

For the lower bound there are $\gg\sqrt X\,W^{5/2}\log X$ sites with $\Delta\le W$ in the block. For $1\le W\le X^\eta$ this follows from the block formula with main term $(\sqrt2-1)\sqrt X\log X\,\Phi(W)$ and error $O(\sqrt X(1+W)^{5/2}\log(2+W))$. Here $\Phi(W)\gg W^{5/2}$ for $W\ge1$, by its positive first layer on bounded widths and its stated large-width asymptotic. Choose a fixed sufficiently small $\eta>0$. For $X^\eta\le W\le h$, the lower bound for the hitting probability is $\gg\min(1,W^{5/2}\log(2W)/\sqrt X)$, which gives the same conclusion. A hit reaches the end $D$ of its plateau within $W/m$ steps and $g_D\le W$. Discarding the last $O(W)$ sites costs a negligible fraction of the hits. Each endpoint receives $O(W)$ of them, proving (2). [Crossing layers, Theorem 1 and equation (13)](../crossing-layers/crossing-layers.tex) and [Crossing scale, Theorem 1](../crossing-scale/crossing-scale.tex)

If $W\to\infty$ and $\log W=o(\log X)$, the count in (2) is asymptotic to $5\sqrt b\,C_b(\sqrt2-1)\sqrt X W^{3/2}\log(XW)$, where $C_b$ is the arithmetic constant in *Witness lifetimes*. For a uniformly chosen jump in this count, $g_D/W$ has limiting distribution function $y^{3/2}$ on $[0,1]$. To transfer the physical terminal count, discard a terminal $(P,s)$ if a different witness of sum at most $s$ occurs at $D$ or $D+1$. At either site the competitor, with offsets translated to $D$, has two outer offsets and sum difference of size $O(W)$. The signed-offset sieve bounds the discarded incidences for **each first label** by $O(\sqrt{XW}\log(2W))$. Its proof sums this bound over the available first labels only in the last step. The terminal constraint above leaves $O(W)$ such labels. Thus $O(\sqrt X W^{3/2}\log(2W))$ terminals are discarded. Each surviving terminal gives a distinct strict jump at $D$, and every strict jump counted in (2) has a terminal witness. The terminal asymptotic now transfers, also at each fixed width $yW$ with $0<y\le1$. The earlier signed-window isolation theorem samples hits with equal weight per parameter. Here each resulting strict jump is counted once. [Witness lifetimes, Theorem 2](witness-lifetimes.tex) and [Pell neighbours, Theorem 5 and its signed-offset sieve](../pell-neighbours/pell-neighbours.tex)

## Finite checks and status

For $(X,b,c)=(128,2,0),(256,3,7),(257,5,30),(512,8,7)$, the existing `first_crossing` routine supplied the integer minima on $[\lfloor X/2\rfloor,3X]$. Grouping equal values gave 1,115 jumps in the four dyadic blocks. Independently inverting the list of minima at each of 5,301 integer levels recovered the same jump intervals. At the thresholds $-1,0,20$ and every observed $\Delta(a)$ in each block, the positive-part telescope and both rounding bounds in the proof of (1) passed 1,165 checks using 65-digit decimal arithmetic with tolerance $10^{-57}$. [Integer minimum oracle](../linear-tail/check_frontier.py)

The estimates leave the unweighted count of all jumps open. Many short plateaus or small increases at large $g_D$ can carry little horizontal or vertical mass. A separate AI referee reviewed the tail, moment, comparison and terminal-count proofs against their cited inputs. Human peer review and a Lean formalization of these deductions remain open. For a finite check, run `python -B -X utf8 check_variation.py` in this directory. The integer checker replays the telescoping and strict rounding inequalities across four blocks, including odd endpoints. [Checker](check_variation.py) · [Recorded output](../pell-descent/checks.txt)
