# 数学研究机会地图

核对日期为 2026 年 12 月 2 日。本轮选取三个结构不同的方向。族 164 的保积变换提供了可独立验证的两色阈值问题，已经进入证明和计算。族 007 把连续三个 Liouville 符号的自然密度问题压缩成一个未知的三阶矩。族 158 给出了平面色数的两个候选值，并把「找到需要六色的有限图」与「决定六色是否足够」分成了两个有不同验收条件的问题。

| 上游起点 | 文献中的开放目标 | 可单独推进的子问题 |
| --- | --- | --- |
| 164，有限和积同色 | 确定两色和积阈值的整除性与增长阶 | 追踪同积因子和的有限路径，构造阈值前着色；本轮已形成定理及勘误证书 |
| 007，普通二点 Chowla 估计 | 对连续三点，在每一个充分大的截止点上证明普通平均趋于零 | 控制素数伸缩后出现的带中心化整除权的三项等差积 |
| 158，平面任意五色着色必有单位同色对 | 确定平面单位距离图的色数究竟是 6 还是 7 | 构造一个允许五色、却强制两个指定点同色的有限单位距离图，旋转拼出可核查的六色下界证书 |

## 总目录、修订与验证范围

固定上游提交 `3344da59991ed94f9ba711217b29c1d760badfa6`。11 月 24 日的 `overview.tex` 按 17 个学科列出 375 个结果族，`CONTENTS.md` 列出 730 篇手稿。按总览中的实际条目计，理论计算机科学有 43 族，组合数学有 37 族，代数与复几何有 36 族，数论有 31 族。一个族可以含主稿、另一种证明或应用；例如 379 把张量几何、复杂性和向日葵应用放在同一族。除主攻的 164 外，本图深入阅读了 007 和 158，两者都有可与外部文献逐条比较的定理陈述。[固定版总览][overview] · [手稿目录][contents] · [仓库说明][readme]

10 月 7 日，分裂阿贝尔八维簇的 Weil 类手稿因迹消去中的符号错误撤回，依赖同一构造的 Kuga–Satake 对应和 K3 曲面乘积两稿一并撤回。同日另有 14 篇修订、13 篇更新所引配套版本。10 月 26 日调整了若干 Comparator 配置，10 月 29 日修正 CM 阿贝尔簇 Hodge 结果的命名空间。11 月 23 日先发布 VP/VNP 稿，24 日又发布族 379、380 的九稿。根 README 所写约 42% 是项目对主要结果形式化覆盖率的描述，历史中的精确数 $300/719$ 属于 10 月 7 日。[逐日修订与撤回记录][history] · [仓库说明][readme]

`lean/formalization.yaml` 和 `lean/docs/` 用于确定覆盖范围。挑战文件陈述待证命题，JSON 指定解答模块、定理名和准许公理。仓库固定 Lean 4.34.1，给出的复核入口是从 `lean/` 运行 `lake env comparator ComparatorChallenges/<名称>.json`，前置工具和依赖见验证说明。成功记录能支持被指定的 Lean 命题。自然语言机制、量词和新推论与这些命题的对应关系须分别核读。本次查读了配置、挑战和公开运行记录，未在本机重编译 Lean 库。[形式化目录][formal] · [仓库验证说明][comp-doc] · [Comparator 的检查契约][comparator] · [工具链][lean-version]

## 164　从保持乘积的变换到精确阈值（本轮主攻）

上游主定理的参数是任意整数 $r,m\ge1$、实数 $R\ge2,D\ge1$。对正整数的任意 $r$ 色着色，手稿主张能取 $a_1<\cdots<a_m$，使所有非空子集的和与积为同一种颜色，并有 $a_1>R$、$a_d>R(\sum_{k<d}a_k+\prod_{k<d}a_k)^D$。第二节的有限区间推论还允许指定所有 $a_j$ 被某个正整数整除，利用紧致性得到区间存在，未给出长度的数值界。[原始定理](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/01_introduction.tex) · [有限区间推论](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/02_framework.tex)

证明先用 Ramsey 选择及有限和定理获得同色的块乘积，再用预测原理处理相应和的颜色，最后在不同尺度上对齐。第八节的更新式给前面的变量分别乘 $k^{p_\ell}$，给目标块的枢轴乘 $k^{-\sum_{\ell\in T_0}p_\ell}$；两组指数之和为零，所以目标块的乘积严格保持。拼接估计与多项式再现属于上游的深层依赖。我们的迁移只取能重新证明的部分：交换整数因子使积精确不动，跟踪两种分解的和。两色时两个和都必须避开同一乘积的颜色，从而获得确定的等式。三个颜色时这一步已失效。[对齐变换的原始 TeX](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/08_alignment.tex)

Hindman–Phulara 的有限问题同时包含了严格的数值端点、双色约束以及对因子下限的依赖，已有表 3 也允许主动反驳候选证明。最初的缺口是区分哪些换因子路径能在给定端点内使用，以及如何同时给出端点前的着色。现在两者已通过有界同积路径和活跃和着色接合。自然语言结论、数值勘误、形式化范围分别记录。[问题档案](../problems/hindman-phulara.md) · [手稿](../papers/sum-product.tex) · [当前核验状态](../RESEARCH_STATE.md)

后续的二阶问题还建立了与乘法表分布的联系。任意同积边的两个端点之和也是一个有两个受限因子的整数。估计短区间里这类乘积的数目，就能找到没有边跨越的整数切口，再从切口构造阈值前的染色。由此得到 $(S(a)-a^3)/a^{5/2}\to+\infty$ 以及定量下界。[二阶增长档案](../problems/second-order.md) · [解析数论来源](../sources/multiplication-table.md)

## 007　普通二点 Chowla 到连续三点

### 已有定理及其机制

令 $\lambda(n)=(-1)^{\Omega(n)}$，其中素因子按重数计。9 月 24 日手稿的定理 1.1 给出绝对常数 $c>0$。对固定整数 $a_1,a_2\ge1$、$b_1,b_2\ge0$，若 $a_1b_2\ne a_2b_1$，则存在依赖这四个系数的 $C>0$，对每个实数 $X\ge3$ 有

$$
\left|\sum_{1\le n\le X}\lambda(a_1n+b_1)\lambda(a_2n+b_2)\right|
\le C\frac{X}{(\log X)^c}.
$$

非比例条件排除了如 $\lambda(n)\lambda(2n)=-1$ 的障碍。论文允许系数有公因子，未给随 $X$ 增长的系数统一的常数。其一般定理针对取值绝对值不超过 1 的两个复乘法函数，给出定性消去。至少一个原始因子对每个固定 Dirichlet 特征 $\chi$ 须满足 $\inf_{|t|\le N}D(f,\chi n^{it};N)\to\infty$，其中 $D(f,g;N)^2=\sum_{p\le N}(1-\mathrm{Re}(f(p)\overline{g(p)}))/p$，只对素数求和。[定理、距离定义与假设的原始 TeX][ch-intro] · [族 007 形式化范围][ch-scope]

定量证明用完全乘法性把间隔 $h$ 的相关搬到以整除条件加权的整数图上。每条边的素因子来自 $J$ 个互不相交的素数集合，每组倒数和约为 $W$。因子 $\mathbf1_{p\mid n}-1/p$ 在均匀剩余类中均值为零。高阶迹按非回退闭游走展开，控制素数重复出现形成的算术关系；谱估计每组只付出平方根量级，而除以的总质量至少为 $W^J$。取大常数 $W$、$J\asymp\log\log X$ 得到负的对数幂。明确的线性代数接口是 `q:noncommuting` 引理，在单边范数、平方和及非回退谱半径均受控时给出投影邻接算子的范数界。原稿还用短区间指数和、有限剩余类分布及有界独立性处理整数区间与模型之间的误差。[方法与依赖][ch-intro] · [闭游走的构造][ch-trace] · [谱转移引理][ch-spectral]

`OrdinaryTwoPointCorrelations.json` 指名 `liouville_log_saving` 等三个定理，挑战中的求和确取 $1$ 到 $\lfloor X\rfloor$。社区在 10 月快照上保存了三个定理的 Comparator 通过日志。该运行表所记挑战文件和配置文件的 Git blob 与本次固定提交逐个相同，分别以 `8764f91c`、`96dbfcd0` 开头。这一比对只涉及这两个文件。Wang 与 Yi 另有论文把二点伸缩方法用于两个仿射形式的动力系统推广。[Lean 挑战声明][ch-lean] · [配置][ch-json] · [社区运行日志][ch-log] · [运行表及哈希][checked-table] · [Wang–Yi 的后续论文](https://arxiv.org/abs/2610.16394)

### 三点问题中的未知量

固定移位 $(0,1,2)$，令 $T(X)=X^{-1}\sum_{n=1}^X\lambda(n)\lambda(n+1)\lambda(n+2)$，以下 $X$ 取正整数。目标是 $T(X)\to0$，容许所有整数截止点。它是 Chowla 高阶猜想的一个特例。Tao–Teräväinen 已证明奇数阶的对数平均消去，也证明普通平均在对数密度为一的尺度集合上消去。Matomäki–Radziwiłł–Tao 已证明每种长度三的符号模式均有正下自然密度。三项结论分别涉及权重、例外尺度、出现频率的下界；截至核对日，所查原始文献仍没有给出这里的所有截止点普通三点极限。[Chowla 原书书目](https://openlibrary.org/works/OL4962168W/The_Riemann_hypothesis_and_Hilbert%27s_tenth_problem) · [奇数阶对数平均](https://arxiv.org/abs/1710.02112) · [普通平均的尺度例外集](https://arxiv.org/abs/1809.02518) · [八种符号的正下密度](https://arxiv.org/abs/1509.01545)

**从二点结论可以推出什么。** 对任意 $\sigma\in\{-1,1\}^3$，设 $P_\sigma(X)$ 是对应三符号窗在 $1\le n\le X$ 的比例。展开指标 $\prod_{j=0}^2(1+\sigma_j\lambda(n+j))/8$。素数定理给出三个一次项为 $o(1)$，007 对三个二次项给出 $O((\log X)^{-c})$。因此

$$
P_\sigma(X)=\frac{1+\sigma_0\sigma_1\sigma_2T(X)}8+o(1).
$$

任意一种模式自然密度为 $1/8$ 就足以推出其余七种也是 $1/8$。二点相关本身仍留下一个自由度。取独立的均匀随机符号对 $(U_j,V_j)$，连续拼接三元块 $(U_j,V_j,U_jV_j)$，再将整个双向序列的块起点均匀平移 0、1 或 2 格。所得过程平稳，任意不同位置的两项都独立，连续三项的积却具有期望 $1/3$。三项从块首出发时乘积恒为 1，另两种起点各留下一个均值为零的独立因子。这给出只凭二点信息无法跨越的限制；上述展开是初等推论，不作新颖性主张。[二点定理][ch-intro] · [已有符号模式问题及定义](https://arxiv.org/abs/1509.01545)

**可以单独研究的一条估计。** 写 $F_h(m)=\lambda(m)\lambda(m+h)\lambda(m+2h)$，$C_h(Y)=Y^{-1}\sum_{m=1}^{Y}F_h(m)$。对每个素数 $p$、正整数 $X$，完全乘法性给出 $F_p(pn)=-F_1(n)$，所以严格有

$$
T(X)=-C_p(pX)-D_p(X),\qquad
D_p(X)=\frac1{pX}\sum_{m=1}^{pX}(p\mathbf1_{p\mid m}-1)F_p(m).
$$

一个充分条件是对 $P<p\le2P$ 的素数取均值，分别证明 $C_p(pX)$ 和 $D_p(X)$ 两个**带符号均值**的绝对值在先取 $\limsup_{X\to\infty}$、后令 $P\to\infty$ 时趋于零。后者正好测量三项等差积与整除条件的耦合，值得先针对它研究。007 的邻接估计只测量边的两个端点；第三项 $\lambda(m+2p)$ 随边长改变，使其无法直接充当固定的顶点权。作为整数算术核对，取 $X=10^4,p=5$，得到 $XT(X)=158$、$pX C_p(pX)=72$、$pX D_p(X)=-862$，满足 $5\cdot158+72-862=0$。恒等式已证明，两个极限估计是研究设想。[可对照的二点谱转移][ch-spectral]

## 158　平面色数与可核查的有限图

### 五色为何矛盾，第六种颜色改变了什么

给平面所有点着色，要求欧氏距离恰为 $1$ 的点颜色不同，允许任意颜色类。Hadwiger 在 1961 年第 40 问中公开表述了这个问题。族 158 的 9 月 23 日手稿定理 1.1 给出 $6\le\chi(\mathbb R^2)\le7$；上界可用周期七色镶嵌实现。下界针对包括不可测着色在内的全部着色。完整问题在 Formal Conjectures 中仍标为开放，六色下界、七色上界分别链接到上游证明。[Hadwiger 原刊第 103–104 页][hadwiger] · [定理及上界构造的原始 TeX][pl-intro] · [Formal Conjectures 问题 508][problem508]

手稿的通用步骤是 `thm:transfer`。对每个正整数 $k$，任意类的正常 $k$ 色着色存在，当且仅当存在可测分割 $A_1,\ldots,A_k$，对每个 $R>0$ 有

$$
\sum_{i=1}^k\int_{B(0,R)}\int_{S^1}\mathbf1_{A_i}(x)\mathbf1_{A_i}(x+u)\,d\sigma(u)\,dx=0,
$$

其中 $\sigma$ 为单位圆上的均匀概率测度。从任意着色到这个条件，手稿对代数点平面上的标签作不变平均，再用旋转不变谱的刚性得到可测分割。反向用密度点把任意有限图平移到典型点，再用 de Bruijn–Erdős 紧致性得到全平面着色。后半段才用五色，证明每个固定圆心在几乎处处方向上的极限调色板至多有两个标签，随后得到界面标签环，并逐一排除长度 3、4、5。三环情形最后在仅剩三种颜色的区域放入 Moser 纺锤。[转移定理与证明入口][pl-intro] · [可测转移的原始 TeX][pl-transfer] · [圆周调色板][pl-palettes] · [标签环的排除][pl-angular]

六色问题仍能使用转移定理，但是五色的局部计数已经改变。以长度五的标签环为例，原稿让 $I(e)$、$O(e)$ 表示去掉负向或正向边端点后的可用颜色。五个颜色全在环上时，论证得到两个集合不交，调色板须各取一色。若另有第六种颜色在环外，它同时属于两集合；在这个方向上，同一个标签就能满足两项取色条件。六标签版本还需重证调色板大小估计并处理长度六的环。此处已能明确指出不能原样使用的引理。[五循环证明中使用不交性的具体位置][pl-angular] · [调色板基数的假设][pl-palettes]

下界的 Lean 挑战把正常着色直接写成对所有复数 $x,y$ 的单位距离条件。独立审查者在旧版 `fd4aeeb` 上仅导入 Mathlib 重述了同一公式，通过 Lean 与独立的 nanoda 内核检查。旧上游配置曾把 `ProperColoring` 列在 `definition_names`，从而只检查该定义的类型。10 月 26 日修订后的本版配置已将该列表置空。七色上界另有挑战；这两项检查都没有给出显式的有限六色图。[挑战中的距离公式][pl-lean] · [本版下界配置][pl-json] · [上界配置][pl-seven] · [独立重述及运行记录][pl-audit] · [社区对配置变更的记录][audit-method]

### 从存在性到有限证书

de Bruijn–Erdős 紧致性定理说明，若每个有限子图均可 $k$ 色染，则整个图亦可 $k$ 色染。因而平面五色不可染已经蕴含某个有限单位距离图 $H$ 五色不可染。手稿据此以 $1/|E(H)|$ 给出在平面等距变换不变平均下同色单位边频率的存在性下界。Heule 与 Przybocki 在 11 月论文中明确记载，当时仍无已知显式的六色平面单位距离图。他们给出的 449 点、2198 边图是五色图，文中同时示范了怎样用圆分域精确坐标和可检查的 SAT 证明核验这类证书。[de Bruijn–Erdős 定理 1](https://combinatorica.hu/~p_erdos/1951-01.pdf) · [手稿中的频率推论][pl-delta] · [Heule–Przybocki 的定理 1.1 及第 2.5 节][hp]

**一个有限构造目标。** 寻找可正常五色染的有限单位距离图 $G$，其中两点 $u,v$ 距离为 $d>1/2$ 且 $d\ne1$，并在每种正常五色着色中都同色。设两份 $G$ 共享 $u$，将第二份绕 $u$ 旋转 $\theta$，令 $\cos\theta=1-1/(2d^2)$。两份 $v$ 的间距满足 $2d^2(1-\cos\theta)=1$，因此构成一条单位边。两端却都被迫与 $u$ 同色，拼出的点集便无法五色染。这个办法只需证明带两个指定点的有限命题。判断强制同色时可固定 $c(u)=1,c(v)=2$，颜色的置换对称性保证一个不可满足性证书覆盖全部异色方案；还应给出 $G$ 本身的一份合法五色着色。坐标和单位边用精确数域算术核对。[纺锤作为强制同色构造的原始出处][moser] · [有限图证书的具体验证方式][hp]

有两个小检查可以缩小搜索范围。第一，若 $G-u$ 可四色染，单独把第五种颜色赋给 $u$，就可使 $u,v$ 异色；交换端点亦然。Heule–Przybocki 报告其 $G_{449}$ 的每个真诱导子图都可四色染，因此这张图本身无论怎样选两点都不能用作上述构件。第二，用三色代替五色，$K_4$ 删去一条边得到的菱形强制那条缺边两端同色，两个正三角形共边实现时两端相距 $\sqrt3$。直接穷举有 6 个合法三色着色。拼接成 7 点 11 边纺锤后，合法三色着色数为 0，合法四色着色数为 384（颜色均具名）。这核对了拼接步骤。新构件的难点在于在五色可染时仍保有端点强制关系。[论文关于删点的记录][hp] · [Moser 与 Moser 原文][moser]

一个明确的五色不可染证书将使六色下界可用有限计算独立复核。要决定完整问题，向上的路线须给出一个**六色**不可染的有限图，从而与七色上界合出答案 7；向下的路线须在整个平面构造正常六色着色，或借 `thm:transfer` 构造满足零积分的弱可测六色着色，从而得到答案 6。两类有限下界差一个颜色，数学结论不同。[当前公开问题][problem508] · [通用转移定理][pl-intro]

[overview]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex
[contents]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md
[readme]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/README.md
[history]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md
[formal]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml
[comp-doc]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md
[lean-version]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lean-toolchain
[comparator]: https://github.com/leanprover/comparator#introduction
[ch-intro]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/introduction.tex#L20
[ch-trace]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/04-paths-trace.tex
[ch-spectral]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/quantitative/07-spectral.tex#L23
[ch-scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/007.md
[ch-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OrdinaryTwoPointCorrelations.lean#L39
[ch-json]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OrdinaryTwoPointCorrelations.json
[ch-log]: https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/OrdinaryTwoPointCorrelations.log#L73
[checked-table]: https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/results.tsv#L253
[hadwiger]: https://www.e-periodica.ch/cntmng?pid=edm-001%3A1961%3A16%3A%3A215#page=3
[pl-intro]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/introduction.tex#L62
[pl-transfer]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex
[pl-palettes]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/palettes.tex
[pl-angular]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/angular.tex#L83
[pl-lean]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EuclideanFiveColor.lean#L7
[pl-json]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EuclideanFiveColor.json
[pl-seven]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlaneColoring.json
[pl-audit]: https://github.com/punk01-shaka/hadwiger-nelson-audit#result
[audit-method]: https://github.com/mathcommunity/oai-math-revised/blob/main/docs/LEAN_CHECKS.md
[pl-delta]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/introduction.tex#L282
[problem508]: https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/508.lean#L42
[hp]: https://arxiv.org/pdf/2611.28518
[moser]: https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/solutions/57DE56E6A9D96787ED5171AC96502746
