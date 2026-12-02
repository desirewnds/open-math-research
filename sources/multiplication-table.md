# 乘法表的全局密度、平方根短窗与两色和积阈值

核对日期为 2026 年 12 月 2 日。记 $S(a)=SP_2(a,2)$。在 $\{a,\dots,N\}$ 的任意两色染色中，要求有 $a\le x<y$ 使 $x+y$ 和 $xy$ 都属于该区间且同色，$S(a)$ 是使此事成立的最小 $N$。本项目的 $m(a)$ 是因子和图中包含所有充分大整数的连通分支的最小顶点。对 $a\ge32$，本地精确公式给出 $S(a)-a^3=a^2(m(a)-2a-1)$。因此把 $m(a)-2a$ 的下界提高到 $\sqrt a$ 的无界倍数，就把阈值的余项提高到 $a^{5/2}$ 的无界倍数。[阈值原始定义与已知下界](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864788095873026-1805864788095873026-8ba97a523d8b33da41948d3787fb627e.pdf) · [本地精确公式及其证明](../papers/sum-product.tex)

## Erdős 与 Ford 的可引用结论

设 $M(N)=|\{ij:1\le i,j\le N\}|$。Erdős 1955 年的 *Some remarks on number theory* 已证明 $M(N)=o(N^2)$，可在原始扫描末页的英文摘要第 3 项定位。1960 年的 *An asymptotic inequality in the theory of numbers* 将其改进为 $M(N)=N^2/(\log N)^{\delta+o(1)}$。后者的书目与指数另经 Brent、Pomerance、Purdum、Webster 的原始算法论文第 1 节核对。以下所有对数均为自然对数。[Erdős 1955 原文](https://users.renyi.hu/~p_erdos/1955-13.pdf#page=4) · [Erdős 文献档案](https://www.renyi.hu/~p_erdos/Erdos.html) · [Brent 等 2021 论文及参考文献 12、13](https://maths-people.anu.edu.au/brent/pd/rpb272-final.pdf#page=2)

Ford 的 *The distribution of integers with a divisor in a given interval* 刊于 *Annals of Mathematics* 168 (2008), 367–433。写

$$
H(X,y,z)=|\{n\le X:\exists\,d\mid n,\ y<d\le z\}|,\qquad
\delta=1-\frac{1+\log\log 2}{\log 2}=0.08607133\ldots .
$$

第 371–373 页给出了下面四项可直接定位的结论。[期刊原文](https://annals.math.princeton.edu/2008/168-2/p01)

| 原文位置 | 结论 | 本题所需的使用范围 |
|---|---|---|
| 定理 1(v)，刊页 371，第三个分段 | 在 $Y>100000$、$100\le y\le\sqrt Y$、$y+1\le z$ 且 $2y\le z\le y^2$ 下，令 $u=\log(z/y)/\log y$，则 $H(Y,y,z)/Y\asymp u^\delta(\log(2/u))^{-3/2}$，常数为绝对常数。 | 允许因子区间的比例 $z/y$ 随参数增长。按 $a$ 平均时可以一次使用整个因子带，并保留下面计算的双对数增益。[原文第 5 页](https://arxiv.org/pdf/math/0401223#page=5) |
| 推论 2，刊页 372 | 固定 $c>1$，若 $1/(c-1)\le y\le X/c$，令 $V=\min(y,X/y)+3$，则 $H(X,y,cy)\asymp_c X/((\log V)^\delta(\log\log V)^{3/2})$。 | 取 $c=2$。即使 $y$ 随 $X$ 变动，只要 $y$ 与 $X/y$ 都介于 $X$ 的固定正幂之间，便可统一使用分母 $(\log X)^\delta(\log\log X)^{3/2}$。这给按参数 $a$ 平均的论证提供了计数。[原文第 6 页](https://arxiv.org/pdf/math/0401223#page=6) |
| 推论 3，刊页 373 | 对 $A(X)=\#\{uv:u,v\le\sqrt X\}$，有 $A(X)\asymp X/((\log X)^\delta(\log\log X)^{3/2})$。 | $X=N^2$ 即普通的 $N\times N$ 乘法表。符号 $\asymp$ 表示上下界只差绝对常数。分解因子上限依赖参数时，推论 2 可以按因子长度分段，从而避免把整个乘法表都算入。[原文第 7 页](https://arxiv.org/pdf/math/0401223#page=7) |
| 定理 2，刊页 372 | 在 $y_0\le y\le\sqrt X$、$z\ge y+1$、$X/(\log z)^{10}\le\Delta\le X$ 下，有 $H(X,y,z)-H(X-\Delta,y,z)\asymp(\Delta/X)H(X,y,z)$。 | 当 $y\asymp\sqrt X,\ z=2y$ 时，$\Delta\asymp\sqrt X$ 低于长度门槛。相邻两个全局上界也无法相减得出短窗上界。[原文第 6 页](https://arxiv.org/pdf/math/0401223#page=6) |

## Shiu 定理及适用的权重

P. Shiu，*A Brun–Titchmarsh theorem for multiplicative functions*，*J. reine angew. Math.* 313 (1980), 161–170，定理 1。设 $f$ 为非负积性函数。其两个增长条件是 $f(p^j)\le A_1^j$ 对每个素数 $p$ 和整数 $j\ge1$ 成立，以及对每个 $\varepsilon>0$，存在 $A_2(\varepsilon)$ 使 $f(n)\le A_2(\varepsilon)n^\varepsilon$。取固定 $0<\alpha,\beta<1/2$，当 $X$ 充分大、$X^\beta<Y\le X$、$q<Y^{1-\alpha}$ 且 $(b,q)=1$ 时有

$$
\sum_{\substack{X-Y<n\le X\\ n\equiv b\bmod q}} f(n)
\ll \frac{Y}{\varphi(q)\log X}
\exp\!\left(\sum_{\substack{p\le X\\p\nmid q}}\frac{f(p)}p\right).
$$

常数只依赖 $\alpha,\beta,A_1,A_2(\cdot)$。本题仅需 $q=1,\ \beta=1/4$。已核对期刊原始出版记录、Pollack 论文首页定理 A 的完整重述及 Nair–Tenenbaum 的无同余限制表述。公开期刊预览仅显示 Shiu 原文首页。[Shiu 原刊与 DOI](https://doi.org/10.1515/crll.1980.313.161) · [Pollack，定理 A](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1) · [Nair–Tenenbaum，第 1 页](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1)

以下短窗界是在本项目中从 Shiu 定理导出的。令 $\omega(n)$ 为不同素因子数，

$$
G(n)=\sum_p\big({\bf1}_{p\mid n}+{\bf1}_{p^2\mid n}\big),\quad
Q(t)=t\log t-t+1,\quad r=e/4,\quad z=e/2,\quad
\kappa=Q(r)=Q(z)=1-\tfrac e2\log 2=0.05791530\ldots .
$$

对 $f_-(n)=r^{\omega(n)}$，有 $f_-(n)\le1$。对 $f_+(n)=z^{G(n)}$，有 $f_+(p^j)=z^{\min(j,2)}\le z^j$。对于 $p\ge z^{2/\varepsilon}$，还有 $f_+(p^j)\le p^\varepsilon$；有限个较小素数各贡献至多 $z^2$，合并即得 $f_+(n)\ll_\varepsilon n^\varepsilon$。两个权重均为积性。同一个素数整除 $d$ 和 $e'$ 时它在 $G(de')$ 中贡献 2，故 $G(de')\ge\omega(d)+\omega(e')$，无需 $(d,e')=1$。若直接取 $z^{\Omega(n)}$，在 $n=2^j$ 上就达不到任意 $\varepsilon>0$ 的增长条件。[Shiu 定理的假设](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1)

具体地，固定 $B,c,C>0$，设 $1\le T\le(\log X)^B$。在 $X$ 附近取一个长度 $Y\asymp T\sqrt X$ 的区间 $I$，要求其右端点与 $X$ 的比值有固定的正上下界。令 $P(I,T)$ 为 $I$ 中具有分解 $n=de'$ 且 $d,e'\in[c\sqrt X/T,CT\sqrt X]$ 的**不同整数个数**。则

$$
P(I,T)\ll Y\,\frac{1+\log(2T)}{(\log X)^\kappa}.
$$

证明取 $L=\log\log X$。对任一因子段 $(U,2U]$，由 Shiu、$\sum_{p\le U}1/p=\log\log U+O(1)$ 及 $\log U\asymp\log X$，其中 $\omega(d)\le rL$ 的整数至多 $O(U(\log X)^{-Q(r)})$。每个 $d$ 在 $I$ 中至多给出 $1+Y/d$ 个倍数。按倍增区间覆盖全部可能的 $d$，区间个数为 $O(1+\log(2T))$，区间左端点之和为 $O(T\sqrt X)=O(Y)$，得到所需上界。若一个表示的两个因子均满足 $\omega>rL$，则 $G(n)>2rL=zL$。在 $I$ 对 $z^{G(n)}$ 用 Shiu 和 Markov 不等式，此类 $n$ 至多 $O(Y(\log X)^{-Q(z)})$。两项相加即得结论。特别地，对固定的因子比例和固定 $C_0>0$，每个 $[X,X+C_0\sqrt X]$ 中这样的乘积都是 $o(\sqrt X)$，且界与区间位置一致。[Shiu 定理](https://doi.org/10.1515/crll.1980.313.161)

Nair 与 Tenenbaum 1998 年的 *Short sums of certain arithmetic functions* 定理 1 允许一类更广的权重。其定义式 (1) 对 $k=1$ 要求 $F(mn)\le\min(A^{\Omega(m)},Bm^\varepsilon)F(n)$ 对互素 $m,n$ 成立。若 $y>1$，区间因子存在性的指示函数满足 $F(1)=0$，而任取整数 $y<d\le 2y$ 又有 $F(d)=1$，故不满足该条件。直接取此指示函数无法把 Ford 推论 2 的指数搬到平方根窗口。有关乘法表间隙的 Kowalski–Kuperberg 定理确定整张表内出现哪些相邻间距，所控制的统计量也不同。本次检索未定位到一个已发表的一般定理，能对每个上述平方根短窗直接给出 Ford 的精确数量级。[Nair–Tenenbaum 原文及定义 (1)](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1) · [Kowalski–Kuperberg 原文](https://arxiv.org/abs/2405.02651)

## 如何连接到 Ramsey 阈值

对两种同积分解 $(up,vq)$ 与 $(uq,vp)$，若其和依次记作 $s,s'$，则 $s+s'=(u+v)(p+q)$。把每条跨过整数切口的边对应到这个乘积，是本项目将乘法表文献转为两色阈值估计的步骤。靠近 $2a$ 的区间取长 $\asymp T\sqrt a$，因子的尺度在 $\sqrt a/T$ 到 $T\sqrt a$ 的常数倍之间，每个不同乘积只能覆盖 $O(T^2)$ 个候选切口。已发表数论定理给出乘积计数，图论中的这三个断言及阈值公式需要本项目的证明。[本地阈值定义与证明](../papers/sum-product.tex) · [原问题工作记录](../problems/hindman-phulara.md)

对每个充分大的 $a$，上文 Shiu 界中的候选乘积比例为 $O((1+\log(2T))/(\log a)^\kappa)$。乘以 $O(T^2)$，可取 $T=c_0(\log a)^{\kappa/2}/\sqrt{\log\log a}$，其中固定 $c_0>0$ 足够小，以保证存在未被覆盖的切口。

密度一的估计在 $X\le a\le2X$ 上平均。设 $T=(\log X)^{\delta/2}(\log\log X)^b$，其中 $b$ 是固定实数。取 $Y=20X$、$y=\sqrt X/(2T)$、$z=\sqrt{10X}$。每个候选乘积的较小因子落在 $(y,z]$，且 $Y,y,z$ 对充分大的 $X$ 满足 Ford 定理 1(v) 第三段的全部条件。此时 $u=\log(2\sqrt{10}\,T)/\log y\asymp(\log\log X)/\log X$，而 $\log(2/u)\asymp\log\log X$。因此满足切口条件的候选乘积在 $[1,Y]$ 中的比例至多

$$
\frac{H(Y,y,z)}{Y}\ll(\log X)^{-\delta}(\log\log X)^{\delta-3/2}.
$$

同一乘积属于 $O(T\sqrt X)$ 个参数窗口。在每个窗口，它最多覆盖 $O(T^2)$ 个切口，而候选切口共 $\asymp T\sqrt X$ 个。双计数给出找不到空切口的参数比例 $\ll T^2 H(Y,y,z)/Y\ll(\log\log X)^{2b+\delta-3/2}$。所以每个固定 $b<3/4-\delta/2$ 都使这个例外比例趋于零。相邻倍增区间求和即得自然密度一的下界，其倍率为 $(\log a)^{\delta/2}(\log\log a)^b$。这个计算只用 Ford 的全局定理。[Ford 定理 1(v)](https://arxiv.org/pdf/math/0401223#page=5)

## 两因子联合估计所用的指数和不等式

对双曲线窄带中同时满足 $P\mid d,Q\mid e$ 的因子对，先写成两个整部和之差。Erdős–Turán 差异不等式把分数部分和转化为有限组指数和，Graham–Kolesnik 定理 2.2 对相位 $hY/j$ 给出所需的二阶导数界。在新稿的参数范围，单个整除条件的总误差为 $O(X^{1/3})$。按素数尺度分组的 Bonferroni 截断只保留 $PQ\le X^{1/250}$ 的条件，所以误差可以同时求和。结合 Shiu 的高尾估计，得到每个平方根短窗里可用于跨边的不同乘积数的上界。[Erdős–Turán 原文，定理 III](https://users.renyi.hu/~p_erdos/1948-02.pdf) · [Graham–Kolesnik，定理 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8) · [本地联合估计全文](../papers/short-interval-moment.tex)

## 同一 Ramsey 命题的查重

| 来源 | 核对到的命题 |
|---|---|
| Hindman–Phulara，2013 年 | 定理 3.1 对所有正整数 $a$ 给出 $S(a)\ge a^2(a+\lfloor2\sqrt a\rfloor)$，故阈值余项中的已证显式倍率趋于 2。定理 3.3 在构造上界时已经运用同积的两种因子和必须同色的约束。猜想 3.4 问 $a\mid S(a)$。这些是本项目使用和加强的直接先例。[原刊](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [作者自存版，第 11–13 页](https://nhindman.us/research/plustimesnumberspost.pdf#page=11) |
| Hindman，2020 年 | 作者的研究回顾再次列出上述下界与平方整除的数值观察，给出问题的历史进展。[作者原稿，第 4 页](https://nhindman.us/research/Survey.pdf#page=4) |
| Green–Sawhney，2025 年 11 月 19 日 v2；Korsky，2026 年 11 月 24 日 v1 | 两文均固定 $x>y>2$，研究颜色数 $r$ 增大。这两个不同参数的界未给出固定两色、最小因子 $a$ 增长时的余项。[Green–Sawhney](https://arxiv.org/abs/2511.09365v2) · [Korsky](https://hexagonmath.org/2611.00978v1) |

查重覆盖原论文题名及作者的后续文献、$SP_2(a,2)$ 的记号及变体，以及与 *multiplication table*、*divisor in a short interval*、*monochromatic sums and products*、*lower bound* 交叉的检索。上述公开资料中未找到同一有限阈值的无界平方根倍率或相同的对数幂下界。这个检索结论支持「可能原创」，优先权仍待专业同行确认。局部乘积界在本文的证据是从已发表定理给出的独立推导，Ramsey 推论的审查状态以项目档案为准。[既有查重记录](INDEX.md) · [研究状态](../RESEARCH_STATE.md)
