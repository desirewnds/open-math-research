# 来源、版本与原创性核查

第四轮以同积分解研究临界奇环，并用最大流最小割定理计算最少同色因子对。相邻参数的研究另用素数倒数的 Mertens 公式及 Tao–Teräväinen 关于连续三个整数的定理。[原始文献的量词、用途及检索范围](critical-obstruction.md)

第三轮的算术输入包括 Chan 的指定除数问题、Erdős–Turán 不等式及 Bourgain 的指数对。已核对定理原文及其适用范围。[短区间除数、上升路径与检索记录](short-divisors.md)

核对日期为 2026-12-02。数论、几何和组合方向的判断采用不同的原始文献。下文分别记录本地重新证明的引理、可独立复算的有限证书和证明中引用的已发表定理。

第二轮的详细文献核对涉及 Erdős 的乘法表、Shiu 的短区间均值与 Ford 的区间除数计数。数论结论的适用范围和针对两色阈值新推论的查重均有单独记录。[乘法表、短区间和二阶阈值](multiplication-table.md)

## OpenAI 快照

公开仓库的默认分支在获取时指向 **3344da59991ed94f9ba711217b29c1d760badfa6**。Git 提交时间是 2026-11-24 16:18:47 UTC−08:00。储存方式是深度 1、按需取对象的稀疏克隆。已获取整个版本的树对象，可用 Git 查看任一文件的对象标识；工作树含目录、历史、总览和选读资料。完整库其余大文件可在需要时按同一提交取回。[固定版本](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) · [上游总览](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.pdf) · [原始目录](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md) · [修订及撤回](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md)

在总览的学科标题下逐项计数，共 17 个学科、375 个不同族编号；在总目录定位论文入口，计得 730 篇。族号保留原始编号，最大值 380。[目录源文件](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex)

| 学科 | 族 | 学科 | 族 |
|---|---:|---|---:|
| 理论计算机科学 | 43 | 组合数学 | 37 |
| 代数与复几何 | 36 | 数论 | 31 |
| 概率与统计力学 | 29 | 微分几何 | 29 |
| 数学物理 | 25 | 算子代数 | 19 |
| 代数 | 18 | 拓扑 | 18 |
| 实与复分析 | 16 | 偏微分方程 | 16 |
| 凸与度量几何 | 15 | 群论 | 14 |
| 动力系统与遍历论 | 12 | 泛函分析 | 11 |
| 数理逻辑 | 6 | 合计 | 375 |

总目录里有 248 个不同的族链接到 Lean 说明页；该数的单位是“族链接”。覆盖的是哪一个命题，要读相应挑战、配置和依赖。上游固定 Lean 4.34.1 和 mathlib 的提交 d13f23b723b8a846827a245b89c10fc7d3f11612。10 月 7 日的 300/719 是一次历史统计。族 164 在目录未列相应 Lean 挑战，也未在形式化清单中找到该手稿；本研究没有从它引入未经检验的定理。族 007 和 158 使用的挑战、外部复核记录与各自局限详见机会地图。[上游验证说明](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/README.md) · [配置索引](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml) · [机会地图](../opportunities/map.md)

## 主选题的来源

| 来源 | 本项目用到的具体内容 |
|---|---|
| OpenAI 族 164，2026 手稿 | 引言的主定理、乘积对齐思路、引用 Hindman–Phulara 的位置；第二节的有限区间推论使用紧致性。与本研究的接点是保持乘积固定而改变和，本地有限阈值证明自含。[引言](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/01_introduction.tex) · [有限区间推论](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/02_framework.tex) |
| N. Hindman 与 D. Phulara，*Some new additive and multiplicative Ramsey numbers*，2013 | 定义、表 3（刊页 84）、定理 3.1 的下界、定理 3.3 用同积产生的等色关系、猜想 3.4。已取出版方 PDF，SHA-256 为 31d7e0753d346973f31bf8fbf883c9fec0425af7f05b8e5c467502b5903b8047。[出版记录](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [出版方 PDF](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864788095873026-1805864788095873026-8ba97a523d8b33da41948d3787fb627e.pdf) |
| N. Hindman，*The Research of Seven Students at Howard University*，2020 | 第 4 页重述两色阈值的平方整除观察，并报告当时尚无一般整除证明。[作者自存版](https://nhindman.us/research/Survey.pdf#page=4) |
| B. Green 与 M. Sawhney，2025-11-19 v2 | 固定最小因子为 3、研究颜色数增大的强迫界。其结论不确定固定两色、最小因子增长时的阈值或整除性。[原预印本](https://arxiv.org/abs/2511.09365v2) |
| S. Korsky，2026-11-24 v1 | 改进同一多色问题的大参数界。正文引族 164；其两端不要求因子同色，仍属颜色数变化的情形。[作者登记的预印本](https://hexagonmath.org/2611.00978v1) |
| Erdős #172 与 Formal Conjectures | 核对所有非空子集（包括单元素）的量词。最新原始题库文件已将 #172 标为 solved 并指向外部 Lean 证明，库内提问文件仍保留占位。外部定理从导入的 HindmanSumsProducts.Main 推出 #172 的精确陈述，末尾有公理审计指令；本项目查阅了声明，未在本机重编该外部工程。同日核对的 teorth 状态表仍将第 172 行列为 open (Lean)，与题目源码所标 solved 有出入。本文记录两份快照，并保留外部定理入口供复查。它们涉及的无限整数染色问题没有给出本文的有限数值阈值。[外部固定版审计入口](https://github.com/cadamcat/hindman-sums-products-lean4/blob/3064cac5f9133a968482886ab1c7a1d69c16207f/audit/Erdos172.lean) · [题目文件](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/172.lean) · [社区状态数据库，第 172 行](https://github.com/teorth/erdosproblems/blob/5b5a9d2e7a22f04d66590a1a666d89fa15043d7c/README.md) |

## 完成候选证明后的检索

重新按作者、论文题名、猜想编号、整除措辞、因子和图、两色阈值、三次渐近式及两组新旧数值查找。检索范围含期刊出版方、作者网站、arXiv、Hexagon、MathOverflow 和 OEIS；另查询 2013 年论文的 Semantic Scholar 引文记录，其返回仅一篇 2017 年动力系统论文，说明该引文索引对本题覆盖很有限。检索到的最接近数学先例是 2013 年定理 3.3 的同积分解和数表后的阈值前着色观察，文稿将这两项归功于原作者；其中两行数值与证书冲突。后续有关变化颜色数的文章不能推出此处结论。[原论文](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [2020 年回顾](https://nhindman.us/research/Survey.pdf) · [多色渐近研究](https://arxiv.org/abs/2511.09365v2) · [2026 年后续](https://hexagonmath.org/2611.00978v1)

截至核对日，在查到的资料中未找到相同的一般整除定理、精确分支公式或这两项勘误。未公开工作、未索引的新稿、不同术语下的已有结果与独立同期发现仍无法排除。状态为**潜在原创**，与证明正确性分开记录。论文和证书仅在本地保存。
