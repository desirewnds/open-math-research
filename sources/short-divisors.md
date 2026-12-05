# 指定区间内的除数与因子和图的上升路径

核对日期为 2026 年 12 月 2 日。设 $s=2a+D$ 是同积的因子和图中的一个顶点。这里用到的算术问题是，在 $2s$ 的右侧找到 $n=2s+v$，使 $v$ 落在指定短段，且 $n$ 有一个大小约为 $a/D$ 的奇因子。Chan 已研究过短区间内具有指定大小因子的整数。把他的指数和方法限制到奇因子，并把每次找到的整数转成严格向上的图边，是本项目的推导。[Chan 原始论文，第 6 节](https://arxiv.org/pdf/0709.2723#page=6) · [因子和图定义](../papers/sum-product.tex)

## Chan 已证明的结论

Tsz Ho Chan 的 *Finding Almost Squares III* 于 2007 年 9 月 17 日提交预印本，2009 年发表于 *Combinatorial Number Theory*，第 7–16 页。第 6 节 Question 1 给定 $0<\alpha\le 1/2$、固定 $0<c_1<c_2\le1$ 和充分大的整数 $X$，询问多小的 $L$ 可保证 $[X-L,X]$ 含有一个能被 $[c_1X^\alpha,c_2X^\alpha]$ 中整数整除的数。Proposition 1 证明，对指数对 $(k,\ell)$ 和每个 $\varepsilon>0$ 可取

$$
 L=X^{\{\alpha(\ell-k)+k\}/(1+k)+\varepsilon}.
$$

证明在其公式 (2) 对倒数相位 $e(hX/d)$ 使用指数对，再用圆周点列的不均匀度估计找出落在短弧内的分母。Conjecture 2 提出的 $L=X^\varepsilon$ 在原文中属于猜想。命题将因子取遍给定区间，应用到本题时需重新核对奇偶、因子下限及两因子互异。[原文 Question 1、Conjecture 2、Proposition 1 及公式 (2)](https://arxiv.org/pdf/0709.2723#page=7) · [出版版](https://doi.org/10.1515/9783110208504.7)

## 奇因子怎样给出一条上升边

取 $P=K a/D$。在 $D\le C_0a^{2/3}$ 的范围，固定 $K$ 足够大以使 $D/P^2\le1$。对整数 $P<p\le2P$ 令 $d=2p+1$。若

$$
 \frac{D}{32P^2}\le\{-2s/d\}<\frac{D}{16P^2},
$$

则 $v=d\{-2s/d\}$ 是正整数，$e=(2s+v)/d$ 是整数。因 $d$ 为奇数，$t=(e-v)/2$ 也是整数。恒等式 $s=(2p+1)t+pv$ 给出下面两种分解。

$$
 (p+1)t\cdot p(t+v)=pt\cdot(p+1)(t+v).
$$

它们的因子和正好是 $s$ 和 $s+v$。这里 $D/16\le pv\le5D/8$，且 $a/p\le D/K$。由 $pt-a=(pD-a-p^2v)/(2p+1)$ 得 $pt\ge a$。在 $D\le a$ 和 $K\ge64$ 下还有 $t\le 3a/(2P)<D/16\le pv$，故两组因子均互异。超出 $D\ge20a^{2/3}$ 后，可固定 $p=\lceil a^{1/3}\rceil$，选 $t\equiv s\pmod p$ 且 $\lceil a/p\rceil\le t<\lceil a/p\rceil+p$，再令 $pv=D-2(pt-a)-t$，大 $a$ 时 $pv>t$。因此只要中间范围内**每个** $s$ 的短弧都有命中，便可从区间底端持续严格上升，进入含所有充分大整数的分支。

## 从指数对到上界

记 $e(x)=\exp(2\pi i x)$。奇分母上的 $\sum e(-2hs/d)$ 等于全区间之和减去偶数的贡献。后一项换元 $d=2j$，仍是纯倒数相位 $e(-hs/j)$。两个区间均可使用 Chan 公式 (2) 背后的指数对估计。记 $M\ge1$ 为傅里叶截断高度，对 $k>0$，Erdős–Turán 不等式将归一化误差界为

$$
 \ll \frac1M+
 M^k a^k P^{\ell-1-2k}.
$$

这里的 $k,\ell$ 已含所选指数对需要的微小损失，估计在 $s\asymp a$、$P\asymp a/D$ 中一致。平衡两项后，要使误差小于上述短弧长度的固定分数，只需 $P^{2+k+\ell}/a$ 有足够幂次的节省。由此得到对每个固定 $\varepsilon>0$，

$$
 m(a)-2a\ll_\varepsilon a^{\,1-1/(2+k+\ell)+\varepsilon}.
$$

Erdős、Turán 的 *On a problem in the theory of uniform distribution. I*，*Indag. Math.* 10 (1948), 370–378，第 4 节 Theorem III 给出按频率 $1/h$ 加权的原始不均匀度不等式。对任意圆周短弧均有效，因而可把弧移到离零正距离处以获得 $v>0$。[Erdős–Turán 原文，Theorem III](https://users.renyi.hu/~p_erdos/1948-02.pdf#page=4) · [Chan 对倒数和的应用](https://arxiv.org/pdf/0709.2723#page=7)

Jean Bourgain 的 *Decoupling, exponential sums and the Riemann zeta function*，*J. Amer. Math. Soc.* 30 (2017), 205–224，第 5 节定理 6 明确给出 $(13/84+\eta,55/84+\eta)$ 对每个 $\eta>0$ 为指数对，正文亦处理截短的求和区间。两坐标的极限和是 $17/21$，所以此处得到 $m(a)-2a\ll_\varepsilon a^{38/59+\varepsilon}$。$\varepsilon$ 来自所引用的指数对，无法从该定理移除。作为核对，经典对 $(1/6,2/3)$ 给 $11/17$；一次差分后使用二阶导数估计也可直接恢复该幂次。[Bourgain 定理 6，预印本第 20 页](https://arxiv.org/pdf/1408.5794#page=20) · [JAMS 出版记录](https://doi.org/10.1090/jams/860) · [Graham–Kolesnik 定理 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8)

Watt 1989 年的对角型结果取 $k=89/560+\eta,\ \ell=1/2+89/560+\eta$，给 $509/789+\varepsilon$。Trudgian–Yang 的 *Toward optimal exponent pairs* 在公式 (1.3) 后给出这条历史链，且在引理 1.1 列出四组新的非对角指数对。其极限坐标和依次约为 $0.8200,0.8354,0.8448,0.8468$，均大于 $17/21$。这些具体结果在本题目标函数上保留 Bourgain 的较小指数。此比较只涉及所列的定理和目标函数。[Watt 原刊](https://doi.org/10.1112/jlms/s2-39.3.385) · [Trudgian–Yang 公式 (1.3)–(1.6) 与引理 1.1](https://arxiv.org/html/2306.05599v3#S1.SS1)

## Ramsey 推论的优先权检索

只研究无穷分支的首点时，还可直接使用 Chan 原命题的无奇偶限制版本。固定在 $s=4k$ 上，把 $db=k+r$ 转成 $4k\to4k+8r$ 的图边。用命题 1 取 $\alpha=1/(2+\kappa+\ell)$ 可独立恢复上界的指数；用猜想 2 则只需要 $\alpha=1/2,c_1=1/2,c_2=1$ 这一组参数。前者为无条件推论，后者的结论依赖猜想。[四倍数构造的证明](../papers/upward-paths.tex)

按原问题作者、$SP_2(a,2)$、两色最小因子阈值、*factor sums*、*short interval divisor*、*exponent pair*、Chan、Bourgain 及具体分数 $11/17,38/59$ 的组合查找。Hindman–Phulara 2013 年原论文定理 3.3 已在两色上界中使用同积的两种因子和，原论文第 3 节的上界为 $a^4$ 量级。Green–Sawhney 2025 年和 Korsky 2026 年的后续稿固定最小因子为 3，改变颜色数。Chan 的原论文已有短除数命中和矩形分解两项算术先例。查到的公开材料中未见用逐顶点上升路径得到的同一 $SP_2(a,2)$ 余项上界。当前记为可能原创，检索无法裁定优先权，也未对未公开工作作判断。[Hindman–Phulara 原刊](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [Green–Sawhney](https://arxiv.org/abs/2511.09365v2) · [Korsky](https://hexagonmath.org/2611.00978v1) · [此前查重记录](INDEX.md)
