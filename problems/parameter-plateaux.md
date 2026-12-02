# 提高最小因子时的连通分支与平台

记 $\theta_0=38/59$。从 $a$ 增到 $a+1$ 时，因子和图的整个连通分支划分保持相同的参数集，其下自然密度严格大于 **44.007%**。另有正下自然密度的起点连续三次保持相同，因而四个参数共用同一个 $m$。平台所指的是分支划分及其最小和 $m$；实际阈值还含有显式因子 $a^2$。每个充分大的倍增区间 $[X,2X]$ 内有 $\gg_\varepsilon X^{21/59-\varepsilon}$ 个参数发生 $\Delta m\ge4$ 的跳跃。以下数学推导已通过独立 AI 审查（L3）。[上升路径的无条件上界](upward-paths.md) · [独立审查](../reviews/parameter-plateaux.md)

## 一步变化的有限判据

将所有 $G_a$ 的顶点集固定为正整数。两个不同的因子和相邻，当且仅当它们来自同一乘积的两组因子，每组的因子互不相等且均不小于 $a$。没有这样的见证时顶点孤立。记 $K_a$ 为包含所有充分大整数的分支，$m(a)=\min K_a$。由 $G_{a+1}\subseteq G_a$ 得 $K_{a+1}\subseteq K_a$，所以 $\Delta m(a)=m(a+1)-m(a)\ge0$。记 $F(a)$ 为从此以后每个整数均有严格上升边的最小起点；则 $[F(a),\infty)\subseteq K_a$。[图、$m$ 和 $F$ 的定义与证明](../papers/upward-paths.tex)

提高参数所删掉的每个见证都以 $a$ 为最小外因子。用同积矩形写成

$$
 a=pt,\qquad
 (pt,(p+u)(t+v)),\qquad ((p+u)t,p(t+v)),
 \qquad p,t,u,v\ge1,\quad ut\ne pv .
$$

内对之和为 $s=2a+pv+tu$，外对之和为 $s+uv$。因此被删见证的最小可能低端点恰为 $2a+B(a)$，其中

$$
 B(a)=\min_{pt=a}
 \begin{cases}p+t,&p\ne t,\\3p,&p=t.\end{cases}
$$

当 $p\ne t$ 时取 $u=v=1$ 达到最小值。当 $p=t$ 时互异条件要求 $u\ne v$，取 $u=1,v=2$ 即可。相同的边可能保有其他见证。[矩形参数化](../papers/second-order-lower-bound.tex)

**完整判据。** 在 $G_{a+1}$ 中，分别检查这些被删见证的两端是否已连通，只需查 $s<F(a+1)$ 的见证。所有检查均通过，当且仅当两图的全部连通分支相同。理由是 $s\ge F(a+1)$ 的两个端点都已在 $K_{a+1}$ 内，而其余见证的乘积至多为 $s^2/4$，故只有有限多项。也可把 $G_{a+1}$ 的分支各缩为一个点，再加入这些低端点见证；包含 $K_{a+1}$ 的新分支的最小原顶点就是 $m(a)$。特别地，

$$
 2a+B(a)\ge F(a+1)
 \quad\Longrightarrow\quad G_a,\ G_{a+1}\text{ 的分支划分相同}.
$$

## 哪些参数必然保持全部分支

固定 $5/8<\theta<2/3$。令 $\mathcal A_\theta$ 为没有因子落在 $[n^{1-\theta},n^\theta]$ 内的整数 $n\ge2$。当 $\theta>\theta_0$ 时，既有上界给出 $F(a+1)-2a<a^\theta$ 对充分大的 $a$ 成立。而 $a\in\mathcal A_\theta$ 时任意 $pt=a$ 都有 $\max(p,t)>a^\theta$，故上述不变判据成立。[上界的量词](upward-paths.md)

$n\in\mathcal A_\theta$ 等价于下面两种互斥情形之一。

1. $n$ 有一个大于 $n^\theta$ 的素因子。
2. 可以在 $n$ 的素因子中指定三个（按重数计），其中任意两个的乘积都大于 $n^\theta$。允许 $n$ 另有较小的素因子。

为证明必要性，将各素因子的对数除以 $\log n$，令 $\alpha=1-\theta$、$w=2\theta-1$。在第一种情形以外，这些数必须都小于 $\alpha$。区间 $[\alpha,\theta]$ 宽为 $w$。由于 $w>1/4$，至多三项大于 $w$。若至多有两项，至多弃掉一个大项，保留一个大项作为起点（没有大项时从零开始），其余小项逐个加入。最后总和大于 $\theta$，每次增量不超过 $w$，必定命中目标区间。若有三个大项，从其中任意一项开始，依次加上所有小项。为了始终避开目标，最后的和必须小于 $\alpha$；其补集即另两个大项之和，因而大于 $\theta$。逆向上，任何因子分解的某一侧含有该大素数，或包含指定三个素因子中的至少两个，因此该侧大于 $n^\theta$。

由此可计算 $\mathcal A_\theta$ 本身的自然密度

$$
 C(\theta)=\log(1/\theta)+
 \int_{2\theta-1}^{1/3}\frac{dt}{t}
 \int_{\max(t,\theta-t)}^{(1-t)/2}
          \log\!\frac{1-t-u}{u}\,\frac{du}{u}.
$$

第一项在 $X<n\le2X$ 内按唯一大素因子计数，使用 $\sum_{p\le y}1/p=\log\log y+B_1+o(1)$ 的 Mertens 渐近式。第二项将三个大素因子从小到大排列，写 $t,u,v$ 为它们的对数除以 $\log X$。极限区域为 $t\le u\le v$、$t+u>\theta$、$t+u+v\le1$，Mertens 公式给出测度 $dt\,du\,dv/(tuv)$。重复的大素因子只占 $o(X)$ 个整数，因为 $\sum_{p>X^c}p^{-2}=o(1)$ 对任一固定 $c>0$ 成立。对远离区域边界且 $pqr\le X^{1-\eta}$ 的三元组，倍数计数是 $X/(pqr)+O(1)$，全部取整误差 $\ll X^{1-\eta}(1+\log X)^2=o(X)$。其余边界薄层可用 $O(X/(pqr))$ 控制每组贡献，因为 $pqr\le 2X$。各积分变量均远离零，让薄层厚度趋零即可。将 $\log n$ 换成 $\log X$ 只改变同样的薄层。该计数在每个倍增区间成立，求和得到自然密度。

令 $\theta\downarrow\theta_0$，由积分的连续性得到

$$
 \underline d\{a:\ G_a,G_{a+1}\text{ 的分支相同}\}
 \ge C(\theta_0),\qquad
 \overline d\{a:\Delta m(a)>0\}\le1-C(\theta_0).
$$

上述三元组若存在就是唯一的。若归一化对数为 $t\le u\le v$，把 $t+u>\theta$ 与 $t+v>\theta$ 相加，再用 $t+u+v\le1$ 得 $t>2\theta-1>1/4$，所以四个这样的因子不能同时存在。数值积分给出 $C(\theta_0)\approx 0.4400714487$，其中单个大素因子的贡献约为 $0.4399512842$。审查还给出有理数严格界。令 $b=1-3\theta_0/2=2/59, x=21/97$，按 $\sigma=t+u+v$ 对三元组积分分层，利用 $1/(tuv)\ge27[1+3(1-\sigma)]$，得到
$$
 C(\theta_0)>
 2\sum_{j=0}^3\frac{x^{2j+1}}{2j+1}+3b^3+\tfrac94 b^4
 =\frac{2154283293194257063068}{4895309906009959098965}
 >\frac{44007}{100000}.
$$
分支变化可能发生在尾部分支之外。全部分支保持相同的参数集是否具有自然密度仍待确定。[截面积和有理数推导](../reviews/parameter-plateaux.md)

## 连续参数与跳跃

取 $\theta_0<\theta<\gamma<e^{-1/3}$。Tao–Teräväinen 定理 1.12 证明，对正下自然密度的 $n$，$n+1,n+2,n+3$ 的最大素因子都大于 $n^\gamma$。对每个固定 $1\le i\le3$ 及充分大的 $n$，有 $n^\gamma>(n+i)^\theta$。于是 $G_{n+1},G_{n+2},G_{n+3},G_{n+4}$ 有相同的全部连通分支。其定理 1.13 对四、五个连续数给出的指数分别为 $0.5322,0.4804$，用于上述判据需要超过 $\theta_0$。McNamara 定理 1.6 还证明，一般正密度稳定集的三项连续交集甚至可以为空。当前推导未给出任意长平台；Balog–Wooley 的长串结果要求每个整数的素因子都小，控制的是相反方向的条件。[Tao–Teräväinen 定理 1.12、1.13](https://arxiv.org/pdf/1904.05096#page=10) · [McNamara 定理 1.6](https://arxiv.org/pdf/2312.08544#page=2) · [Balog–Wooley 原文](https://doi.org/10.1017/S1446788700001750)

另一方面，$\sum_{X<a\le2X}\Delta m(a)=2X+o(X)$。在同一倍增区间内，上文已有至少 $(C(\theta)-o(1))X$ 个零增量。令 $\theta\downarrow\theta_0$，得到

$$
 \liminf_{X\to\infty}\frac1X \sum_{X<a\le2X}(\Delta m(a)-3)_+
 \ge 3C(\theta_0)-1>0.32 .
$$

这里的 $0.32$ 可以用有理数比较核实。在三维积分域内，$1/(tuv)\ge27$。按 $t=\theta/2$ 分成两段，区域体积是 $\int_{2\theta-1}^{\theta/2}(t-2\theta+1)^2\,dt/4+\int_{\theta/2}^{1/3}(1-3t)^2\,dt/4=(1-3\theta/2)^3/9$。故 $C(\theta_0)\ge\log(59/38)+24/59^3$。取 $x=21/97$，用 $\log(59/38)>2(x+x^3/3+x^5/5)$ 便得到所写小数的严格下界。每一步 $\Delta m(a)\ll_\varepsilon X^{38/59+\varepsilon}$，故该块中有 $\gg_\varepsilon X^{21/59-\varepsilon}$ 个 $\Delta m(a)\ge4$ 的参数。此处给出跳跃总量和频数，最大跳跃是否无界仍待证明。

有限例子中，已存证书给出 $m(73)=\cdots=m(77)=178$，以及 $m(133)=302,\ m(134)=317$。穷举 $2\le a\le120$ 核对了首个被删见证的低端点，用 59 次整幂比较对 $2\le n\le30000$ 核对了两类素因子判据。两类分别出现 14,813 次和 42 次，其余 15,144 个整数有平衡因子。所有比较均可用 Python 标准库重跑。书面证明达到 L3，平台密度论证尚待 Lean 形式化和人类同行评审。[原始参数数据](../experiments/component-values.csv) · [复算程序](../experiments/parameter_plateaux.py) · [运行日志](../experiments/parameter-plateaux.log)
