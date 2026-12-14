# 研究状态 · 2026-12-12

## 平衡乘积的最大间隔与可连接的优质路径

[本轮手稿](research-next/product-routes/product-routes.pdf) · [定理和 Lean 入口](research-next/product-routes/README.md) · [干净构建记录](research-next/product-routes/lean-checks.txt)

令 $G_i(X)$ 为 $1\le d\le e\le(1+1/i)d$ 的乘积集合中，右端点不超过 $X$ 的相邻两项之差的最大值，等因子允许。对任一固定整数 $i\ge1$，原严格两色问题的 $S(a)-a^3=a^{5/2+o(1)}$ 与 $G_i(X)$ 具有次幂上界等价。也等价于 Chan 在 $\alpha=1/2$ 处任一固定正有理端点窗口版本。给定 $1\le u<v\le w$，每个 $n\ge1$ 和充分大的 $x$ 都应有正整数 $d,e$，使 $u\sqrt{x}/w\le d\le v\sqrt{x}/w$，$de\le x$ 且 $(x-de)^n\le x$。这补上了旧笔记中从阈值估计回到固定常数的逆向推论。上述等价命题的真假仍然开放。

固定整数 $b\ge8$，令 $H=6a+30$。控制 $[1,12a]$ 内最大完整间隔的整数 $g\ge4$ 给出沿同一剩余类的递增路径，起点偏移 $O_b(\sqrt a\,g^{3/4})$。每一步满足 $(1-4/b)(s-2a)^2\le4aj<(s-2a)^2$，在首次进入 $[H,\infty)$ 时停止。$a\ge\max(32,b)$ 时保证至少一步。反向若对每个 $32\le a\le X$ 有 $(S(a)-a^3)^2\le a^5T$，$T$ 为正整数，则 $G_i(X)\ll_i T^2$。另有无条件精确公式，整数 $i\ge2$ 时，$i^2\le X<4i^2$ 上 $G_i(X)=2i-1$，到 $X=4i^2$ 首次升至 $2i$。

本轮新数学命题均有 Lean 自然数版本。用固定 Lean 4.16.0 在空目录从源码重建 20 个模块，包含 15 个新增模块，111 份传递公理报告中 83 份是本轮新定理。独立 AI 审查与人类评审分开记录。L4 限于索引映射的已证明命题。旧稿的筛法和分布定理未在本轮补形式化。下一步优先攻关固定 $i=1$ 时所有大整数的单侧覆盖，或寻找多项式量级的反例区间。下方保留此前各轮的历史状态。

## 原两色阈值的统一下界与整数步的典型损失

记 $B(a)=(\log a/\log\log a)^{1/4}$。本轮在原问题的严格因子条件下证明，对每个充分大的整数 $a$，有 $S(a)-a^3\gg a^{5/2}B(a)$。旧下界中的对数指数约为 $0.04303$，现提高到 $1/4$，同时保留了 $\log\log a$ 分母。证明在短区间内同时筛选连续 $h$ 个移位，比较原数与因子对的存活比例。在 $h\asymp\sqrt{\log a/\log\log a}$ 且常数充分小时找到了整段没有指定范围除数的整数。它们阻断所有经过相关切口的同积路径，还给出连续的孤立顶点。[手稿](research-next/arithmetic-barriers/arithmetic-barriers.pdf) · [结论索引与复算](research-next/arithmetic-barriers/README.md)

对上一稿的实数边界，当 $k\ge C\sqrt a/B(a)$ 且绝对常数 $C$ 充分大时，$C_k(a)/a^3-(r_k(a)-1)\gg B(a)/\sqrt a$。单个切口的可跨越性则由附近乘积的位置及两个因子的相对大小共同决定。此处没有断言首个失效的圈长已经确定。[单个切口](research-next/arithmetic-barriers/cuts.tex) · [区间筛法](research-next/arithmetic-barriers/blocks.tex) · [阈值与精度下限](research-next/arithmetic-barriers/threshold.tex)

令 $J_a(E)$ 表示从因子和 $2a+E$ 出发的最大上升步长，无上升边时取零。令 $T=D/\sqrt X$。在定理 2 的两种抽样下，$E^2/(4a)-J_a(E)$ 的典型尺度为 $(T/\log T)^{2/3}$。整数 $E$ 在 $[D,2D]$ 上均匀抽样。若 $a$ 独立均匀取自 $[X,2X]$，适用范围为 $(\log X)^{3/2+\varepsilon}\le T\le X^{3/10-\varepsilon}$。若固定任意 $a=X$，下限改为 $X^{1/4+\varepsilon}$。这里 $0<\varepsilon<1/40$ 固定。平方参数有精确例外，整数 $r\ge2,k\ge3$ 满足 $J_{r^2}(rk)=\lfloor(k^2-1)/4\rfloor$。起初一组等距采样恰好只取到了这类点。[计数与二阶矩](research-next/arithmetic-barriers/steps.tex) · [两种抽样](research-next/arithmetic-barriers/sampling.tex) · [平方网格](research-next/arithmetic-barriers/SquareSteps.lean)

本轮有独立 AI 数学审查和有限复算。七条新 Lean 声明覆盖了从无除数区间到有限着色下界的推论、孤立性与平方网格上的最优跳长。区间的解析存在性、渐近与分布定理有书面证明。人类同行评议与优先权待确认。[核验记录](research-next/arithmetic-barriers/checks.txt)

原始余项是否对每个 $\varepsilon>0$ 满足 $O_\varepsilon(a^{5/2+\varepsilon})$ 仍然开放。单步抽样不能推出路径选中的顶点服从同一分布。下一步应研究短区间内平衡乘积的最大空隙，以及相邻跨边能否通过共同端点连接。以下各节保留当时的研究状态。

## 奇圈阈值的实数边界、临界曲线和周期修正

在原和积图中，$C_k(a)$ 是出现长度至多 $2k+1$ 的简单奇圈所需的最小截断。设 $F(x)=1+x^2/4$，$r_k(a)>2$ 满足 $F^k(r_k(a))=a(r_k(a)-1)$。对充分大的 $a$，一致于所有整数 $k\ge2$，有 $C_k(a)/a^3=r_k(a)-1+O(a^{-1/1000})$。当 $2\le k\le a^{1/1000}$，误差可取 $O(a^{-3/1000})$，且首个截断处的最短奇圈恰有 $2k+1$ 条边。证明用首步的四次多项式平方剩余条件、保持分母和剩余类的同积变换以及末步同余，构造了能精确闭合的整数奇圈。[英文手稿](research-next/odd-cycle-transition/odd-cycle-transition.pdf) · [定理与验证索引](research-next/odd-cycle-transition/README.md)

这解决了 12 月 3 日手稿中关于一般奇圈的两个问题。若 $2^k=o(\log a)$，写 $\lambda=1/(2^k-1)$，则 $C_k(a)/a^3=4a^\lambda-1-\lambda+o(1)$。固定 $k$ 时二阶项有完整极限。若 $(\log a)/2^k\to\tau>0$，则极限为 $G^{-1}(\tau)-1$，其中 $G(x)=\lim_{j\to\infty}2^{-j}\log(F^j(x)/4)$。例如 $a=2^{2^k}$ 时该极限在 $6.712473427049$ 与 $6.712473427050$ 之间。[定理 4、5 与区间证书](research-next/odd-cycle-transition/phase.tex)

再令 $\ell=\log_2\log a$，$m=k-\ell\to\infty$ 且 $k\le a^{1/1000}$。这时 $4a^3/(C_k(a)-a^3)=m-\log m+\Pi(\ell)+o(1)$。函数 $\Pi$ 连续，以 1 为周期。有理区间证书证明其振幅（上确界减下确界）大于 $1.24\times10^{-7}$。独立 AI 审查核对了书面证明，并以另一种算法复算两处相位值。Lean 证明从满足条件的网格链得到原图中的简单奇圈。解析估计、网格链的存在性与周期函数证书仍在这一形式化范围之外。[Lean](research-next/odd-cycle-transition/GridCycle.lean) · [核验记录](research-next/odd-cycle-transition/checks.txt)

下一步值得追问，当允许的圈长更长、起点更接近最小因子和时，哪些整数障碍会使实数边界失去精度。原始无限制阈值 $S(a)$ 的平方根指数上界依然开放。以下 12 月 3 日的研究摘要保留当时的问题状态。

## 限定奇圈长度后，和积着色矛盾首次在哪里出现

在原着色图中，令 $C_k(a)$ 为首次出现长度至多 $2k+1$ 的简单奇圈所需的截断。当 $2^k=o(\log a)$ 时，$C_k(a)\sim4a^{3+1/(2^k-1)}$。固定 $k$ 后，写 $\lambda=1/(2^k-1)$，则 $(C_k(a)-4a^{3+\lambda})/a^3$ 的下极限为 $-1-\lambda$。经过同一乘积的两条边限制了下一步所能达到的因子和，整数分解给出能闭合成圈的匹配构造。手稿还给出近极值时每一步的因子尺度，以及 $S(a)\le N\le Ca^3$ 整个区间的奇围长公式。[本地手稿](research-next/odd-cycle-spectrum/odd-cycle-spectrum.pdf) · [定理、依赖和复算](research-next/odd-cycle-spectrum/README.md)

当 $a\ge2$ 时首个三角形唯一，精确截断为 $a^2(4a^2-2a-2)$。达到它的三角形已见于 Halbeisen 2004 年的构造。Hindman 和 Phulara 记录了 $3\le a\le9$ 的实例，Busenhart 的博士论文给出了相关连续下界。此次写出整数端点和等号情形，并用 Lean 4.16.0 在原图定义下核验了完整三角形定理。一般奇圈的渐近定理有书面证明和独立 AI 审查。$2^k$ 与 $\log a$ 同阶的过渡区间仍未解决。[原始文献与形式化范围](research-next/odd-cycle-spectrum/README.md) · [Lean 源码](research-next/odd-cycle-spectrum/OddCycleSpectrum.lean)

对原阈值本身，一篇附记证明 $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$ 对每个正 $\varepsilon$ 成立，等价于在幂次宽度内的单侧平衡乘积覆盖性质。这个上界仍是开放问题。另一篇附记计算了阈值前一格的着色数。设 $Z(a)$ 为两色带标签的避免着色数，则 $\log_2 Z(a)/(S(a)-1)\to\log(3/2)$，右侧取自然对数。[等价命题与有限分量](research-next/odd-cycle-spectrum/balanced-products.md) · [着色计数与三素因子修正](research-next/odd-cycle-spectrum/avoiding-colourings.md)

## 最小越界和跳动时，两个内侧因子怎样移动

设 $b\ge2$ 为固定非平方整数，$c\ge0$ 为固定整数。内侧因子的最小和为 $B(a)$，严格跳点指 $B(D+1)>B(D)$，在跳前取最优因子 $x<y$。从 $[X,2X)$ 的全部严格跳点依次观察，除了 $O_{b,c}(X^{4/5})$ 对相邻跳点外，两个最优因子区间严格嵌套，两端移动都大于 $X^{1/5}$。有并列最小见证时，对每一种选取同时成立。例外比例为 $O((\log X)^{-2/5})$。每个有序因子各自的累计上升量和累计下降量都至少为常数乘 $X\log X$。证明把因子差的平方与 $\sqrt b\,B(D)$ 的小数部分联系起来，再利用跳幅总和只有 $O(X)$。[手稿](research-next/record-spacing/record-spacing.pdf) · [定理 1 与推论 2、3](research-next/record-spacing/factor-motion.tex)

记 $\Delta(D)=B(D)-2\sqrt{D(bD+c)}$。在 $\Delta(D)\le X^\sigma$ 的严格跳点中均匀抽样，能以正下比例保持左右同时孤立的临界距离指数为：$-1<\sigma<0$ 时为 $(1-\sigma)/2$，$0<\sigma<1/5$ 时为 $(1-3\sigma)/2$。低于该指数时有正下比例两边均无邻点；在临界幂次内，两边都有邻点的概率趋于一。零指数处的固定宽度和缓慢增长宽度分别有精确条件。符号分解的零项可能对应真实且不同的乘积，手稿给出了可排除这些碰撞的参数条件及一个越界反例。[定理 4、5 与引理 6](research-next/record-spacing/isolation.tex) · [有限反例](research-next/record-spacing/check_records.py)

对终止于相邻窗口且既约分母接近的物理见证，给出连通分量的共同本原方向、度数尾部及其全部正阶矩。公共方向对 $W\le\epsilon X^{1/3}$ 成立；在 $b=2,c=0$ 时存在 $W/X^{1/3}\to100\sqrt[3]{4}$ 的无限族，同一顶点的两条弦行列式为 $1$。这个反例确定了宽度指数的最优性。即使只保留比当时最小和高至少 $\kappa W$ 的见证，仍能达到度数分布的相同数量级。因而成簇的见证可以大量集中在偏离最优值的位置。[定理 7、推论 9、10 与定理 11 的索引](research-next/record-spacing/README.md)

本轮写出了证明并进行了独立 AI 复核。六条局部 Lean 声明均通过内核检查。整数核验覆盖 5,380 个参数实例、4,820 个真实跳点、751 个有严格改进见证的终止分解，并复算了临界反例的六个结式。全体跳点数的精确量级、邻点距离的完整分布和原两色着色阈值的最优余项仍然开放。人类同行评议和优先权仍待确认。这一手稿属于本地研究分支。[复现命令与记录](research-next/record-spacing/checks.txt)

## 终止参数接近的分解为什么成簇

固定非平方整数 $b\ge2$ 和整数 $c\ge0$，令 $R(a)=2\sqrt{a(ba+c)}$。一个越过目标 $(b+1)a+c$ 的见证由乘积 $P$ 与内侧和 $s$ 确定。记 $D(P)$ 为该乘积仍有合格外侧分解的最后整数参数，在 $D=D(P)$ 按最小合格外侧因子取两个内外因子比的较小既约分母 $d$。考虑在各自终点仍然合格、且 $s-R(D)\le W$ 的见证。取某个只依赖 $b,c$ 的适当常数 $K$，要求两个终点都在 $[X,2X)$，满足 $0<\lvert D-D'\rvert\le KW$ 和 $0<\lvert d-d'\rvert\le Kd\sqrt{W/X}$。在 $(\log X)^4\le W\le C_0X^{1/5}$ 内，若两个分母都在 $[X^{1/4},\sqrt X]$，有序见证对的数目为 $\asymp W^3\log^2(2W)$。若都在 $[\sqrt X/2,\sqrt X]$，其数目为 $\asymp W^3\log(2W)$。同一对终点可以对应多对见证，见证也可能没有取得最小内侧和。[英文手稿](research-next/square-clusters/square-clusters.pdf) · [定理 6、一般分母区间与证明](research-next/square-clusters/matching-pairs.tex)

两个分解的因子变化在两条双曲线上各给出一条弦。若两边都发生变化，这两条弦的整数行列式的绝对值趋于零，因而行列式最终为零，从而得到公共的本原方向 $(m,-n)$。每个方向的计数上界是 $O(W^3/(mn))$，在成对的平方数附近可以构造达到该量级的足够多的方向。在最高分母区间，$m$ 与 $n$ 的比值有上下界，只剩一个对数因子。[上界的整数方向证明](research-next/square-clusters/nearby-divisors.tex) · [研究索引](research-next/square-clusters/README.md)

令 $h=X^{1/5}(\log X)^{-2/5}$。在宽度 $h$ 下对参数均匀抽样，见证数的每个 $q>3$ 阶矩都发散。此前用高阶矩估计全部严格跳点数目的充分条件，尚有可能成立的范围缩至 $5/2<q\le3$。见证成簇时，真实极小值仍可能只变化少数几次。对原目标 $6a+30$ 的一个有限样本，69 个连续参数共享 144 个见证，区间内的极小值跳了 14 次。全体严格跳点数目的量级与原着色阈值的最优余项仍待确定。[定理 1 至 3](research-next/square-clusters/square-clusters.tex) · [整数复算与五条局部 Lean 声明](research-next/square-clusters/checks.txt)

另有一项关于真实跳点的结论。对 $b=5,c=30$，设 $W\to\infty$ 且 $\log W=o(\log X)$，在 $[X,2X)$ 内对满足 $\Delta(D)\le W$ 的严格跳点均匀抽样。终点前含终点的最后 $\lfloor W^2\rfloor$ 个参数以趋于一的概率共享唯一极小见证。它因外侧小因子无法再满足下界而终止的极限概率是 $4/13$，因外侧和达不到下一目标而终止的极限概率是 $9/13$。后一种情形的六种整数差额在极限中等可能。该结论有独立 AI 推导、复核和八个有限样本。极限比例及上述各渐近数量有书面证明。人类同行评议与优先权仍待确认。[完整推导与有限样本](research-next/crossing-process/terminal-causes.md)

## 最小越界和在短区间内怎样变化

固定非平方整数 $b\ge2$ 和整数 $c\ge0$，记 $B(a)$ 为一步越过目标 $(b+1)a+c$ 的最小内侧和。令 $h(x)=x^{1/5}(\log x)^{-2/5}$，在 $[X,2X)$ 上均匀取整数 $a$。对每个 $1\le n\le h(X)$，增量 $Z=B(a+n)-B(a)$ 介于 $h(X)$ 的两个适当正常数倍之间的概率为 $\asymp n/h(X)$，且 $\mathbf E Z^p\asymp_p n h(X)^{p-1}$ 对 $3/8<p<7/2$ 成立。特别地，若 $n=o(h(X))$，则 $Z/n$ 依概率趋于零，其均值却趋于 $2\sqrt b$。均匀抽取整数输出水平，考察最后可达参数 $F(s)$，则其增量满足同阶估计，平均速度趋于 $1/(2\sqrt b)$。这两种抽样由同一个有限整数矩形的行计数和列计数联系。[英文手稿及证明](research-next/crossing-process/crossing-process.pdf) · [定理 1、2 与复现索引](research-next/crossing-process/README.md)

原目标 $6a+30$ 有一个可精确计数的现象。固定 $t>0$，在宽度 $t h(a)$ 下，把每个见证按乘积与内侧和 $(P,s)$ 只计一次，并在成比例增长的区间内取其最后参数。存续期间更换最小合格外因子的见证比例趋于 $2/13$。若改为从两次都看见同一见证的观测中均匀抽样，间隔为 $\lfloor r t h(a)/(2\sqrt5)\rfloor$，则每个固定 $1/3\le r<1$ 所见的更换比例均趋于 $1/13$。充分大的见证最多换一次。小参数反例 $2520=45\cdot56$ 在 $b=5,c=0,t=30$ 下连续有效五步，最小外因子依次为 $18,18,20,20,21$。[切换证明及抽样定义](research-next/crossing-process/reflected-switches.tex) · [反例与审查记录](research-next/crossing-process/reflected-switches.md)

若两个不同见证的规范分母满足 $d_1d_2\le\sqrt X$，在手稿所规定的正面积对数分母区域内，按参数与有序见证对抽样，二者共同有效区间的归一化长度趋于密度 $20l(1-l)^3$。对固定正长度分母指数区间 $I\subset[1/5,1/4]$，只给每个命中参数一票，先令 $X\to\infty$ 再令 $t\downarrow0$，则有条件地在有界归一化观测区间内以趋于一的概率只看到一个见证。对全部严格跳点的无权计数，目前能把可能超出 $O(X/h(X))$ 的部分定位在大分母区域：每个固定 $A>0$ 下，具有分母不超过 $X^{1/4}\exp(A(\log X)^{2/5})$ 的极小见证的跳点至多有 $O_A(X/h(X))$ 个。大分母总数、完整极限分布和原着色阈值的最优余项仍开放。[成对见证证明](research-next/crossing-process/endpoint-pairs.tex) · [跳点分母界](research-next/crossing-process/short-records.tex)

手稿有独立 AI 数学审查。六条 Lean 声明核对了有限矩形恒等式、反射因子的终止条件及跨过切换的离散计数。解析估计与极限比例由书面证明覆盖。整数程序用枚举得到的 4,808 个图最小值对照了行计数和列计数以及两端的截断，另复核了 1,437 次因子切换和两次观测的见证重叠。人类同行评议与学术优先权仍待确认。[验证记录](research-next/crossing-process/checks.txt)

## 跳点前的最小越界和与整体跳幅

设 $B(t)$ 为最小一步越界内侧和，$\Delta(t)=B(t)-2\sqrt{t(bt+c)}$。固定非平方整数 $b\ge2$、非负整数 $c$ 和正整数 $d$，取满足 $s^2=4a(ba+c)+d^2$ 的正整数中心。若正数 $N=c^2-bd^2$ 不是完全平方，向左回看 $K$ 步，最小值的变化位置由有限组具有共同倍率的几何数列确定，变化次数是常数乘 $\log K$ 加有界误差。若 $N$ 为完全平方，两个因子坐标各自的平方自由部分固定，越界和由两种朝向的整数平方网格确定，变化次数渐近为一个正系数乘 $\sqrt K$。这些关于真实最小值的公式在 $1\le K\le\eta(\log a)^{1/10}(\log\log a)^{-9/10}$ 同时成立，$\eta>0$ 依赖固定参数，中心须充分大。[英文手稿](research-next/pell-descent/pell-descent.pdf) · [精确结果与依赖](research-next/pell-descent/README.md)

原目标 $6a+30$ 给出两种情形的对照。因子差为 $1$ 时，每条轨道的每个奇偶类只有一个相位，变化位置的渐近倍率是 $(9+4\sqrt5)^2$。因子差为 $10$ 时，中心为 $a_n=L_{2n}-3$，两个奇偶类的变化次数都是 $(7/5+117\sqrt5/100)\sqrt K+O(\log(2K))$。均匀取滞后 $k$，$\Delta(a_n-k)/\sqrt{2k}$ 的极限分布在零点附近恰为 $13y^2/(40\sqrt5)$。有限中心可能有额外分解，例如 $a_6=319$ 往左一步的真实下降是 $2$，网格本身给 $0$。[具体轨道证明](research-next/pell-descent/lucas-records.tex) · [复算记录](research-next/pell-descent/checks.txt)

在整个 $[X,2X)$ 上，令 $h=X^{1/5}(\log X)^{-2/5}$，取 $Y$ 为跳幅或前一常值段长度。分别对这两个量，都有 $\asymp X/h$ 个跳点满足 $ch\le Y\le Ch$（此处 $c,C$ 表示适当的正常数），而 $\sum Y^p\asymp Xh^{p-1}$ 对 $1\le p<7/2$ 成立。证明按输入参数和按输出整数水平分别抽样，将两种超额分布以望远镜求和联系起来。全体跳点的无权计数以及原着色阈值的最优余项仍开放。新手稿和整体变差证明已通过独立 AI 书面审查，11 条整数代数声明在 Lean 4.16.0 下通过内核检查。人类同行评议和优先权仍待确认。[整体跳幅与常值段证明](research-next/witness-lifetimes/jump-variation.md) · [形式化源码](research-next/pell-descent/PellDescent.lean)

## Pell 参数两侧的最小越界和

设 $B(a)$ 是一步越过目标 $(b+1)a+c$ 的最小内侧和，$b\ge2$ 为非平方整数，$c\ge0$ 为整数。固定正整数 $d$，沿 $s^2=4a(ba+c)+d^2$ 的正整数解，充分大时 $B(a)=s$，而且 $a$ 恰好结束一段常值区间。记 $L(a)$ 为以它结尾的常值段长度，$Q(a)=B(a+1)-B(a)$ 为随后跳幅。若 $c^2-bd^2>0$，$L(a)$ 有界而 $Q(a)$ 发散。若 $c^2-bd^2<0$，$Q(a)$ 有界而 $L(a)$ 发散。两种情况下发散的一侧都至少是 $(\log a)^{1/10}(\log\log a)^{-9/10}$ 的一个正常数倍。证明把附近的另一次分解映到一条整数系数三次曲线。当三次式有三个不同的根时，整点高度受到限制。产生有界前向跳幅的重根情形可由同一 Pell 轨道两个指标的中点构造。[英文手稿](research-next/pell-neighbours/pell-neighbours.pdf) · [精确命题、依赖与复现](research-next/pell-neighbours/README.md)

对原目标 $6a+30$，分界正好落在 $d=13$ 与 $14$ 之间。取 $d=14$，全部充分大的中心参数是 $a_n=F_{2n}-3$，其中 $F_j$ 为斐波那契数。偶数指标的跳幅最终为 $14$，奇数指标最终为 $36$。手稿还给出了向前多个参数的完整公式，以及 $d=1$ 时两条轨道的四种最终常值段长度。一个有限例外出现在 $a_4=18$ 处，此时$B(18)=94$、$B(19)=99$，只跳了 $5$。在 $Xw\to\infty$ 且 $Xw=o((\log X)^{1/6}(\log\log X)^{-3/2})$ 时，从 $[X,2X)$ 内误差至多 $w$ 的参数中均匀抽样，$\log Q(a)/\log(Xw)$ 依概率趋于 $1/2$。[定理 1、推论 3–4 与第 5 节](research-next/pell-neighbours/pell-neighbours.tex)

独立 AI 复核了原整点定理、符号判别、两个抽样范围和带正负平移的筛法。直接整数枚举核查了 609,525 组带符号的参数，以及斐波那契族两个滞后下的 82 个实际最小值。Lean 4.16.0 在零信任级别核验了 14 条范数、三次曲线与轨道构造的代数声明。渐近结果和外部高度估计的应用由书面证明覆盖。原着色阈值的最优误差、所有跳点总数的最优对数因子、单条轨道上发散一侧的真实增长率以及学术优先权仍待确定。[验证记录](research-next/pell-neighbours/checks.txt) · [形式化源码](research-next/pell-neighbours/PellNeighbours.lean)

## 一个越界见证能持续多久

固定非平方整数 $b\ge2$ 和整数 $c\ge0$，目标为 $H(a)=(b+1)a+c$，实数边界为 $R(a)=2\sqrt{a(ba+c)}$。每个乘积 $P$ 有一个只由其因子决定的最后可用参数 $D(P)$。同一乘积和内侧和 $(P,s)$ 一旦在非递减的和上界下形成越界见证，便连续有效至 $D(P)$。计算这个端点只需考察 $bz^2+cz=P$ 的正根两侧最近的合格因子。因而可以把在各参数处累计的见证数换算成独立见证的数目及其存续长度。[六页英文手稿](research-next/witness-lifetimes/witness-lifetimes.pdf) · [精确命题与依赖](research-next/witness-lifetimes/README.md)

在固定的参数块 $[uX,vX)$ 中，若 $W\to\infty$ 且 $\log W=o(\log X)$，把满足 $\Delta(a)\le W$ 的连续整数合并为极大区间。均匀选一个这样的区间，其长度 $L$ 归一化为 $y=2\sqrt b L/W$ 后，极限密度是 $\tfrac32\sqrt{1-y}$。均匀选一个命中参数，所处区间的归一化长度密度则是 $\tfrac{15}{4}y\sqrt{1-y}$，两式均在 $0<y<1$ 上成立。证明还控制了相邻整数各自只有一个见证、两个见证却不同的情况。在典型宽度 $t h(a)$，$h(a)=a^{1/5}(\log a)^{-2/5}$，已经求得同一见证跨过前后两次观察的极限概率，多个见证接续组成的完整区间分布仍开放。[定理 2、3 与公式 (11)](research-next/witness-lifetimes/witness-lifetimes.tex)

最小越界和 $B(a)$ 最终非递减。对每个正整数滞后 $j(a)=o(h(a))$，从自然密度为一的起点出发，$B$ 在 $[a,a+j(a)]$ 上处处相同。到下一次严格增加的等待时间除以 $h(a)$ 的极限分布、跳点数的最优对数因子，以及原着色阈值的最优误差都仍待解。独立 AI 审查核对了全稿。两种直接整数枚举核对了 5,026 次见证出现，另复算 640 个最小值及其等待时间。Lean 4.16.0 以零信任级别检查了 12 条关于见证和端点的声明。渐近定理有书面证明，人类同行评审与优先权确认仍待完成。[验证记录](research-next/witness-lifetimes/checks.txt) · [形式化源码](research-next/witness-lifetimes/WitnessIntervals.lean)

## 同一参数上的两个越界见证

固定非平方整数 $b\ge2$ 和整数 $c\ge0$，在 $[X,2X)$ 上均匀取整数 $a$，窗口宽度为 $t\,a^{1/5}(\log a)^{-2/5}$。对一个越界见证 $(P,s)$，选最小的合格外侧因子 $A$，让 $d$ 等于两个内侧因子除以 $A$ 后的较小既约分母。对不同的有序见证对，设 $\beta_i=\log d_i/\log X$。当 $d_1d_2\le\sqrt X$，在整个三角形 $\beta_i\ge1/5,\ \beta_1+\beta_2\le1/2$ 上，每单位面积的极限平均见证对数量为 $4C_b^2(t_1t_2)^{5/2}$。分母可一大一小，乘积边界也包括在内。一个关键是互反比值 $z,b/z$ 若在同一参数出现，其同余条件迫使两组外侧因子互为反射，规范化后只算一个见证。[英文手稿](research-next/crossing-correlations/crossing-correlations.pdf) · [精确命题、依赖与复现](research-next/crossing-correlations/README.md)

从满足这些条件的有序见证对中均匀取样，两个越界误差占各自窗口宽度的比例在极限中独立，各自的分布函数为 $y^{5/2}$。若只看 $d\le X^{1/4}$ 的见证，其方差和均值有同一极限。对原目标 $6a+30$ 和 $t=1$，至少有一次越界的参数比例下极限至少为 $0.011675675\ldots$，上极限至多为 $0.070467861\ldots$。完整命中概率、超过分母乘积界的二阶相关和三见证相关仍待解。[定理 1 与推论 2、5](research-next/crossing-correlations/crossing-correlations.tex)

独立 AI 推导与全稿复核覆盖了互反退化、复合模数、窗口的交集与三角形边界。图枚举和斜率枚举在 36,864 个有限参数实例上逐项一致，核对 4,299 个分母乘积满足界限的有序异见证对。七条 Lean 声明核验互反斜率的约分、同余与因子交换。渐近结果有书面证明，人类同行评审与优先权确认仍待完成。[计算与内核运行记录](research-next/crossing-correlations/checks.txt)

## 越过首个临界宽度的计数与典型尺度的见证数

对非平方整数 $b\ge2$、固定整数 $c\ge0$，设 $F_N(w)$ 为 $a\le N$ 中一步越界误差 $\Delta(a)\le w$ 的正整数个数。令 $U=1+w$，本稿得到 $F_N(w)=\sqrt N\log N\,\Phi(w)+O_{b,c}(\sqrt N U^{5/2}\log(2U))$，在 $0\le w\le N^{1/5}$ 上一致。函数 $\Phi$ 是显式的分层和，每过一个高度 $h/\sqrt b$，就增加一项平方根。外侧因子的反射可能使不同表示恒等；把这些表示合并后，固定窗口内其余重合在前 $N$ 个参数中只贡献 $O(\sqrt N)$。例如 $a(2a+2)=(a+1)2a$ 必须作为一个乘积计数。[英文手稿](research-next/crossing-layers/crossing-layers.pdf) · [结果、依赖与复现](research-next/crossing-layers/README.md)

若 $w\to\infty$ 且 $\log w=o(\log N)$，则 $F_N(w)\sim C_b\sqrt N w^{5/2}\log N$，主系数与固定平移 $c$ 无关。对原目标 $6a+30$，$C_5=26/(15\pi^2 5^{1/4})$。进一步，在典型尺度 $h_*(a)=a^{1/5}/(\log a)^{2/5}$ 内，统计每个参数的不同“乘积与内侧和”见证，$[X,2X)$ 上的平均见证数趋于 $26/(25\pi^2 5^{1/4})$。因此至少有一次见证的比例上极限至多约为 $7.05\%$。典型尺度的命中概率与完整分布还取决于多个见证能否在同一参数聚集。[定理 1、2 及推论 4](research-next/crossing-layers/crossing-layers.tex)

独立 AI 全稿复核了同余筛、取前缀的误差以及从方向数到见证数的换算。两种整数算法逐项核对了 64,512 个参数实例，得到 15,011 个不同见证和 12,907 次参数命中。八条 Lean 声明核查碰撞不变量、恒等退化与有符号约数的唯一性；渐近定理有书面证明，人类同行评议与优先权尚待确认。原着色阈值的最优误差仍开放。[计算核查](research-next/crossing-layers/checks.txt) · [形式化源码](research-next/crossing-layers/LayerCollisions.lean)

## 哪些参数使一步越界误差极小

沿用 $H=(b+1)a+c$ 的一步越界最小起始和 $B(a)$，记 $\Delta(a)=B(a)-2\sqrt{a(ba+c)}$，其中 $b\ge2$ 为非平方整数，$c\ge0$ 为整数。在 $0<w\le1/\sqrt b$、$Nw\ge2$ 上，$a\le N$ 中满足 $\Delta(a)\le w$ 的正整数个数为 $K\sqrt{Nw}\log(Nw)+O_{b,c}(\sqrt{Nw})$。对原目标 $H=6a+30$，系数为 $10/(\pi^2 5^{1/4})$，恰为齐次目标 $H=6a$ 的两倍。原因在于齐次情形可由大于 $\sqrt b$ 的因子比唯一代表一次命中，而正平移时短分母可来自任一侧。窗口闭端点允许额外的外侧因子对，证明按每个固定倍率区间里有界多个例外处理。[六页手稿](research-next/rare-crossings/rare-crossings.pdf) · [命题、依赖与复现](research-next/rare-crossings/README.md)

当 $0<w\le w_0<1/\sqrt b$ 且 $Xw\to\infty$，在 $[X,2X)$ 中均匀选择一次命中，$\Delta/w$ 的极限分布函数为 $\sqrt t$。它与位置、归一化的对数分母渐近独立。对有界窗口内的临界逆矩，$N^{-1/2}\sum_{a\le N,\,\Delta(a)\le w}\Delta(a)^{-1/2}\sim(K/4)\log^2(Nw)$。同一计数方法给出 Pell 轨道在对数相位圆上的均匀分布，逐弧段的绝对误差为 $O(D)$，其中 $D$ 是内侧因子差的上界。[推论 3、定理 4 和定理 5](research-next/rare-crossings/rare-crossings.tex)

两种整数枚举在 1,671,168 个参数实例上逐项相符，另以两种方法核查三组完整 Pell 周期。独立 AI 复核了全稿与端点条件。Lean 4.16.0 从源码核验四条关于矩形分解及分母的整数声明；渐近计数与极限律有书面证明。人类同行评议、优先权和典型尺度上 $\Delta(a)/h(a)$ 的极限分布仍待解决。公开候选版的状态另见定理索引。[复算记录](research-next/rare-crossings/checks.txt) · [Lean 源码](research-next/rare-crossings/RareCrossings.lean) · [候选版索引](RESULTS.md)

## 哪些参数决定逆矩平均的振荡

对固定非平方整数 $b\ge2$、整数 $c\ge0$，沿用一步跨越 $H=(b+1)a+c$ 时的最小误差 $\Delta(a)$。令 $A_N=N^{-\sigma}\sum_{1\le a\le N}\Delta(a)^{-\sigma}$。当 $\sigma>5/6$ 时，本轮给出了对每个整数 $N$ 都渐近准确的公式。选一个保持必要同余条件的正范数一单位 $\lambda>1$，则 $A_N=P_\sigma(\log_\lambda(4bN+2c+2b))+o(1)$。周期函数的每个跳跃对应一条有符号 Pell 轨道。差为 $d$ 的内侧因子产生大小为 $(4\sqrt b/d^2)^\sigma$ 的跳跃。相位中的半个整数步长决定一次跳跃究竟发生在哪个 $N$。对任意固定正窗口 $\Delta\le w$，同一公式的临界指数是 $1/2$。[英文手稿](research-next/pell-profile/pell-profile.pdf) · [命题、依赖与复现](research-next/pell-profile/README.md)

按 $1/N$ 加权抽取截止参数，平均量 $A_N$ 有绝对连续的极限分布。密度由跨越每个给定高度的跳跃数决定。按通常的等概率抽样，极限分布随末端相位变化。对原目标 $6a+30$，周期函数在截止变量上的最小乘法周期为 $9+4\sqrt5$。当 $\sigma=1$ 时，$\liminf A_N$ 在 $[7.426319,7.481514]$，$\limsup A_N$ 在 $[25.379105,25.434300]$，对数加权均值在 $[13.63432060,13.63482116]$。齐次目标 $3a$ 的对应均值恰为 $\pi^2/\log(3+2\sqrt2)$。[定理 1–3 与齐次情形](research-next/pell-profile/pell-profile.tex)

独立 AI 推导检查了解族、采样论证和理想计数，另有全稿复核。整数筛算至 $d=10^7$，无限尾项用解析界包住。原目标前 1,024 个 $d$ 的 4,969 个代表元由独立的平方枚举核对。Lean 4.16.0 在 `--trust=0` 下检查四条整数声明。全称渐近结论有书面证明，人类同行评议与优先权仍待完成。典型误差 $\Delta/h(a)$ 在自然密度下是否存在唯一极限分布仍然开放。[复算记录](research-next/pell-profile/checks.txt) · [形式化源码](research-next/pell-profile/PellProfile.lean)

## 一步边界的典型尺度与逆矩

对固定非平方整数 $b\ge2$、整数 $c\ge0$，令 $\Delta(a)$ 为从目标 $H=(b+1)a+c$ 下方一步越界的最小起始和减去 $2\sqrt{a(ba+c)}$。上一稿留下的 $\Delta(a)/a^{1/5}$ 现在可以确定为在自然密度意义下趋于零。更精确地，典型尺度为 $h(a)=a^{1/5}/(\log a)^{2/5}$。对每个固定 $0<t\le1$，在 $[X,2X)$ 内出现 $\Delta(a)\le t h(X)$ 的比例，其下极限与上极限都在 $t^{5/2}$ 的两个正常数倍之间。不同分母范围里，有理斜率的数量与每个斜率命中同余条件的概率互相抵消，留下对数个贡献量相当的范围。[六页英文手稿](research-next/crossing-scale/crossing-scale.pdf) · [定理、依赖与复现](research-next/crossing-scale/README.md)

每个充分大的倍增区间还含有 $\Delta(a)=O(1/X)$ 的参数。对固定 $\sigma>0$，该区间内 $\Delta^{-\sigma}$ 的平均值与 $h(X)^{-\sigma}+X^{\sigma-1}$ 同阶。在 $\sigma=5/6$ 时典型项仍多出 $(\log X)^{1/3}$，超过 $5/6$ 后极小误差决定平均值的量级。特别地，虽然 $\Delta$ 在自然密度意义下趋于无穷，倒数的前 $N$ 项平均始终有界却不收敛。沿一族 Pell 参数，相邻两项平均值之差趋于 $4\sqrt b$。对原目标 $H=6a+30$，新尺度还给出连续模型与整数距离相差一步的窗口，并确定了单步窗口在密度一意义下的最优量级。[定理 4、推论 5 的证明](research-next/crossing-scale/crossing-scale.tex)

单独上下文独立重建了频数界与逆矩结论，并审查了全稿。三个 Lean 声明以 4.16.0 从源码核验了短分母及公共模数的整除关系。双算法核对了 3,840 个有限窗口；另对 41,984 个参数完整计算了边界，在 83 个连续倍增区间核对了极小误差证书。渐近结论依据书面证明，未获人类同行评议或优先权确认。下一项问题是 $\Delta/h(a)$ 是否有唯一极限分布。已经得到的两两相关估计还不足以控制三组及以上的同余事件。原着色阈值的最优误差项与无穷分支首点到尾部的距离仍然开放。[Lean 源码](research-next/crossing-scale/CrossingScale.lean) · [复算实录](research-next/crossing-scale/checks.txt)

## 线性目标的一步边界与整数距离

在同积因子和图中，对固定整数 $b\ge2,c\ge0$，令 $H=(b+1)a+c$，$B(a)$ 为能一步连到 $[H,\infty)$ 的最小起始和（起点须小于 $H$）。记 $R=2\sqrt{a(ba+c)}$。当 $b$ 不是平方数时，每个充分大的 $a$ 都满足 $0<B(a)-R\ll_{b,c}a^{1/5}$，且 $\log(B(a)-R)/\log a$ 在自然密度意义下趋于 $1/5$。虽然典型差距随参数增长，但 $a(B(a)-R)$ 的所有有限子列极限恰为 $d^2/(4\sqrt b)$，其中 $d=1,2,\ldots$。当 $b$ 为平方数时，每个充分大的参数都有 $B(a)=\lfloor R\rfloor+1$。[六页英文手稿](research-next/linear-tail/linear-tail.pdf) · [命题、证明依赖与复现](research-next/linear-tail/README.md)

对原目标 $H=6a+30$，此前距离公式中有界余项的分布也得到确定。若 $a^{3/4}=o(d)$、$d=o(a)$，在 $[d,2d]$ 的整数中均匀选起始偏移 $D$，则 $L_a(2a+D)-4a/D-\log(a/D)$ 的极限分布是在长度为一的显式区间上均匀分布。对几乎所有整数参数，接近连续模型起点阈值的一整个区间同时出现多走一步的现象。该结果允许最短路径下降。无限分支首点 $m(a)$ 的距离增长阶仍然开放。[书面证明的定理 3、推论 6、定理 7](research-next/linear-tail/linear-tail.tex)

独立 AI 分别重建了一步边界、迭代模型和多步延迟的论证，另有全稿复核。三条 Lean 声明核验了严格的边界不等式和证明计数所用的整数恒等式；一般渐近定理的依据为书面证明。双算法得到 560 组相同的精确结果，另在 21 个起点用整数下界与实际路径确认了最短距离。[Lean 源码](research-next/linear-tail/LinearTail.lean) · [检查记录](research-next/linear-tail/checks.txt)

## 从同积因子和到尾部的最短距离

本地研究分支从公开候选版的发布提交继续。令 $L_a(2a+D)$ 表示从因子和 $2a+D$ 到 $[6a+30,\infty)$ 的图距离，每条边要求有同积的两组不同因子，四个因子均至少为 $a$。对所有充分大的 $a$，在 $a^{3/4}\le D\le a$ 上一致有

$$
L_a(2a+D)=\frac{4a}{D}+\log\frac{a}{D}+O(1).
$$

常数项误差来自整数取整损失的总和。下界适用于任意方向的路径，上界由严格上升路径实现。在 $a^{38/59+\varepsilon}\le D=o(a)$ 上另证距离渐近于 $4a/D$，最短或渐近最短路径的倒数偏移具有统一的极限形状。临界奇环长度因此得到含对数的显式下界。首个尾部分支顶点 $m(a)$ 的距离增长阶仍然开放。[本地手稿](research-next/sharp-tail-distance/sharp-tail-distance.pdf) · [定理、范围、审查和复现](research-next/sharp-tail-distance/README.md)

两份独立 AI 推导和一次全稿复核涵盖书面证明。五个 Lean 声明验证了整数恒等式、严格跳长上界及一种矩形边，并接合公开版的图定义。完整渐近定理以书面证明为据。该研究分支的验证清单覆盖当前本地文件，公开候选版仍以原标签标识。[本轮检查记录](research-next/sharp-tail-distance/checks.txt) · [已发布的候选版](https://github.com/desirewnds/open-math-research/tree/ef770af5b21d604679ac04ba7f47125e69ffda9f)

## 第一版研究记录 · 2026-12-02

## 第四轮结论

将 $[1,N]$ 中的 $x+y$ 与 $xy$ 连边（$a\le x<y$），记所得图为 $\Gamma_{a,N}$。$M=S(a)$ 是第一次出现奇环的端点，此时不可能给每个顶点染两色之一并使每条边两端异色。对 $a\ge32$ 继续使用原有精确公式 $m=\min K$、$k=m-a-1$、$M=a^2k$，其中 $K$ 是包含所有大因子和的同积分支。

- **阈值处的全部矛盾。** 在 $N=M$ 时，每个简单奇环都依次走过 $m,\ a(k+1),\ M$ 或其逆序。对 $M\le N<M+a^2$，所有奇环仍须经过 $m$，并可逐一对应到明确的二部图路径。单位容量最小割同时给出任意染色中同色因子对数的最小值及两两边不相交的奇环数的最大值。[第四轮英文手稿](papers/critical-odd-cycles.pdf) · [中文推导](problems/critical-odd-cycles.md)
- **最短奇环长度。** 令 $L_a$ 为同积因子和图中从 $m$ 到 $[6a+30,\infty)$ 的距离，允许走向较小的和。整个区间 $M\le N<M+a^2$ 一致满足 $\operatorname{og}(\Gamma_{a,N})=2L_a+2\log_2\log a+O(1)$。前一项由最小和如何离开 $2a$ 附近决定；后一项来自因子和从 $O(a)$ 达到至少 $2\sqrt M$ 所需的步数。$L_a$ 在这个最小起点的增长阶仍未确定。[独立推导及小参数反例](reviews/critical-girth-proof.md) · [全稿复核](reviews/critical-girth-manuscript.md)
- **有限反例。** $a=54$ 时公共二边段的保证到 $N=225773$ 为止，紧接着就有长为 31 的奇环绕过中点。$a=37$ 从 $N=81584$ 增至 $81585$，最短奇环从 27 边减为 25 边，最少同色因子对从 1 对增至 2 对。[原图复算日志](experiments/critical-window-verification.log) · [整数证书与程序](experiments/verify_critical_windows.py)
- **相邻参数。** 在共同顶点集上，$a$ 与 $a+1$ 的整个同积分支划分相同的参数集，其下自然密度严格大于 $44.007\%$。正下自然密度的起点有连续四个参数共用同一划分。该平台指分支与 $m$，对应的各 $S(a)$ 仍须各自代入公式。[算术证明与开放问题](problems/parameter-plateaux.md) · [独立审查和有理数界](reviews/parameter-plateaux.md)
- **可信度。** 整窗奇环定理、渐近式和平台证明获独立 AI 审查（L3）。规范染色的同色边、活跃乘积的两个邻点、下界中的原图路径投影及整数增长界，经语义核对和 Lean 4.16.0 从空目录构建（L4）。完整渐近式的构造上界与密度证明仍以书面证明为据。尚无人类同行评审或优先权认定。[Lean 定理与核验边界](lean/README.md) · [文献记录](sources/critical-obstruction.md)

## 第三轮结论

对每个固定的 $\varepsilon>0$ 和所有充分大的整数 $a$，得到
$$
 S(a)-a^3\ll_\varepsilon a^{156/59+\varepsilon},\qquad
 F(a)-2a\ll_\varepsilon a^{38/59+\varepsilon}.
$$
$F(a)$ 是从此每个因子和都有一条直接向上同积边的起点。小于 $F(a)$ 的整数也可能属于无穷分支。新的无条件余项指数约为 $2.64407$ 加任意正损失，改进了第一轮的 $8/3$。同一区域内，从 $2a+D$ 到 $[6a+30,\infty)$ 的最少边数为 $\asymp a/D$，其中 $C_\varepsilon a^{38/59+\varepsilon}\le D\le a$。[第三轮英文手稿](papers/upward-paths.pdf) · [陈述、证明机制与剩余问题](problems/upward-paths.md)

- **上界与条件推论。** 每步从短区间选一个奇因子，构造出同积且和更大的一对新因子。Erdős–Turán 不等式与 Bourgain 定理 6 保证每个起点都能迈出下一步。另一条只走四的倍数的路线表明，Chan 短区间除数猜想在 $\alpha=1/2$ 的特例将推出 $S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}$。后式的无条件证明仍然待解。[文献与归属](sources/short-divisors.md) · [论证审查](reviews/upward-paths.md) · [全稿审查](reviews/upward-manuscript.md)
- **精确参数。** 当 $a=10^{10}$ 时，$S(a)=a^3+690802a^2$。下界来自既有空切口，上界另有一条 70,938 步的四因子证书，通到显式无穷路径。二维矩形枚举对 17 个指定参数给出 $m,F$，并在 $4\le a\le256$ 上同独立的乘积分组逐项核对。[精确数据与复现](experiments/upward-thresholds.md) · [单路证书](experiments/explicit-tail-path.log)
- **可信度。** 无条件渐近上界、条件推论和图距离结论已有独立 AI 书面审查（L3）。两种整数步、任意路径的长度下界 $3a\le nD$，以及从逐点证书回到原染色阈值的推论经 Lean 内核验证（L4）。人类评审与优先权鉴定待完成。[Lean 声明与日志](lean/README.md)
- **接续点。** 研究每个短区间里是否存在指定大小的除数，或直接让一个稀疏的起点序列一直连到尾部。举例说，若每个 $[X-X^{1/4+\eta},X]$ 都含有一个具有 $[X^{3/8}/2,X^{3/8}]$ 中某个除数的整数（每个固定 $\eta>0$），则会得到 $21/8+\varepsilon$ 的余项指数。

## 第二轮结论

前一轮提出 $S(a)-a^3$ 是否可能为 $O(a^{5/2})$。本轮证明以下极限沿所有正整数成立，定量下界也覆盖每个充分大的整数。
$$
\frac{S(a)-a^3}{a^{5/2}}\longrightarrow+\infty,\qquad
S(a)-a^3\gg a^{5/2}\frac{(\log a)^{\delta/2}}{(\log\log a)^{\gamma/2}}.
$$
这里 $\delta=1-(1+\log\log2)/\log2$，$\gamma=\log(1/\log2)/\log2$，两项指数分别约为 $0.04304$ 与 $0.26438$。定性发散有初等证明。一致定量界还需在短区间内联合估计两个因子，Ford 定理 1(v) 给出自然密度意义下的进一步加强。新手稿直接构造阈值以下的合法染色。[第二轮英文 PDF](papers/second-order-lower-bound.pdf) · [问题档案与精确量词](problems/second-order.md)

1. **新机制。** 同积边的两个端点之和本身能分解成两个有界整数。带内每一个被跨越的整数切口都对应一个这种乘积，一个乘积能对应的切口数由最大跳长控制。乘积过少，便留下足以给出阈值下界的空切口。
2. **验证。** 空切口着色、跨边参数化与分隔切口到不同乘积的单射已用 Lean 从源构建（L4）。最终渐近式经过独立 AI 数学审查（L3），其解析部分尚待全程形式化。388 个小窗口的最大跳长与原始乘积分组逐项一致，14 个指定切口另由平方差方法核验。[形式化范围](lean/README.md) · [联合估计审查](reviews/joint-factor-moment.md) · [手稿审查](reviews/second-order-manuscript.md) · [整数实验](experiments/README.md)
3. **学术状态。** 所查文献中未见相同的两色阈值推论，原创性标为潜在原创。研究仅在本地存档。[依赖与检索](sources/multiplication-table.md)
4. **下一项研究。** 已知上界仍为 $S(a)-a^3=O(a^{8/3})$。平方根尺度不可达之后，可以考察是否对每个 $\varepsilon>0$ 有 $S(a)-a^3=O_\varepsilon(a^{5/2+\varepsilon})$。只给出局部碰撞或每个切口的跨边均不足以构造通向无穷分支的路径。

## 第一轮结论

对每个正整数 $a$，令 $S(a)$ 为最小的 $N$，使 $[1,N]$ 的任意两色染色都有 $a\le x<y$，且 $x+y,xy\le N$ 同色。工作稿给出下列结果。

| 命题 | 证据 |
|---|---|
| 对 $a\ge32$，$S(a)=a^2(m-a-1)$，$m$ 是同积因子和图中含所有充分大整数的连通分支的最小顶点 | L4。Lean 从有限染色定义证明端点两侧，论文还给出求 $m$ 的有限算法 |
| 所有 $a\ge1$ 满足 $a^2\mid S(a)$，所有 $a\ge3$ 满足 $S(a)\le2a^3$，并且 $S(a)/a^3\to1$ | L4。小参数与全称公式在同一个有限区间定义上接合。极限通过等价的整数量词检查。原作者的猜想 3.4 要求 $a\mid S(a)$ |
| 2013 年表 3 的 $S(53)=210675$、$S(54)=215784$ 需修正为 **219102**、**224532** | L4。每个修正值有阈值前的合法染色、阈值处的奇环，并有独立于一般公式的两端 Lean 证明 |
| $a\ge32$，$p=\lfloor(a/2)^{1/3}\rfloor$ 时，$a^2(a+\lfloor2\sqrt a\rfloor)\le S(a)\le a^3+a^2(3p^2+8p+4)$ | L4 的整数表述。下界重得原作者结果，上界的新推论为 $S(a)\le a^3+3\cdot2^{-2/3}a^{8/3}+8\cdot2^{-1/3}a^{7/3}+4a^2$。实数幂换算列于正文 |

**阅读入口。** [英文手稿 PDF](papers/sum-product.pdf) · [LaTeX 源码](papers/sum-product.tex) · [原问题与关键障碍](problems/hindman-phulara.md) · [原始论文](https://doi.org/10.4310/JOC.2013.v4.n1.a4)

## 分阶段记录

1. **目录与机会。** 在固定提交中核对了 730 篇手稿、375 族及历史撤回。族 164 的同步和积手稿提供了保持乘积的变换思路，由此进入两色有限阈值的研究。[族 164 研究笔记](opportunities/map.md) · [来源索引](sources/INDEX.md)
2. **选题。** 2013 年的原问题同时有可证伪的数表与全称整除猜想，2020 年原作者仍提到该问题。族 164 对固定目标块作补偿伸缩，在有限二色模型中可改用两次保持同一乘积的整数重分解。原方法的解析定理没有作为本地证明的前提。
3. **推导与实验。** 先得到两个因子和相差 $q^2-p^2$ 时的有界等色路径，再用步长 3 与 5 连通大整数区间。决定精确下界的是同时作和与积的顶点。直接搜索原图提供与分支推导独立的证书。[实验参数、运行输出与数据](experiments/README.md)
4. **对抗审查。** 新鲜上下文分别审查了移位、完整阈值论证和交付稿。重点反驳尝试包括遗漏 $x<y$、在有限截止点误用无穷路径、把连通误认为区间诱导子图连通、积的多个表示导致染色不一致。与出版表格的冲突触发了独立原图重算，最后确认 105 行里 103 行相符。手稿补上族 164 已有的紧致性推论和原作者对 $2a^3$ 的问题归属。[移位审查](reviews/shift-lemma.md) · [一般证明审查](reviews/component-threshold.md) · [完整稿审查](reviews/manuscript-referee.md)
5. **形式化。** 固定 Lean 4.16.0，使用其自带库。总定理量化所有正整数与有限区间上的任意染色，使用的严格因子条件与原文相符。两套独立构造的区间定义由无公理的双向定理连接。公理审计只列出 Lean 标准的命题外延、商类型公理和经典选择。每个小参数及两项勘误均有整数证书。整套源码在没有本项目预编译文件的目录用内核参数 `--trust=0` 重建。[声明、核验范围与复现](lean/README.md) · [干净构建和公理日志](lean/clean-build.log)
6. **原创性。** 检索了原文、作者回顾、近期预印本、公开问题库和引文索引，在所查来源中未发现同一一般定理或相同勘误。新颖性状态为**潜在原创**。未获人类专家评审，研究材料未对外发布。[检索范围及限制](sources/INDEX.md)

## 可信度与接续点

三份独立 AI 审查与英文自含证明提供 L3 证据，以上逐项标出的整数结论另达 L4。独立证书检查器逐对检查了 4,526,104 个合法因子对，并验证 35 条奇环。真实余项阶仍未知，人类同行评议与学术优先权确认均待完成。

**第一轮留下的两个方向**是构造从 $2a+O(\sqrt a)$ 起步的无界路径，或证明这些位置仍在有限分支。第二轮证明后一情形对每个固定的平方根常数最终成立。原来的显式路径起点至少为 $2a+a/p+p^2$，优化 $p$ 只能得到 $a^{2/3}$ 量级的偏移，改进上界需要不同的连通构造。
