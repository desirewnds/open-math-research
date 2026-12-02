# 临界奇环及参数平台的文献记录

核对日期为 2026-12-02。第四轮沿用本项目已经证明的精确分支公式和上行距离估计。新问题针对原始有限和积图的全部简单奇环、最短奇环长度，以及提高最小允许因子后整个同积图的连通分支如何改变。[分支公式](../papers/sum-product.tex) · [上行距离定理](../papers/upward-paths.tex)

| 原始来源 | 本轮实际使用的内容和条件 |
|---|---|
| N. Hindman、D. Phulara，*Some new additive and multiplicative Ramsey numbers*，2013 | 刊页 81 的定义要求 $a\le x<y$ 且 $x+y,xy$ 两个数在同一色中。定理 3.3 的证明确实用到同一乘积的多个分解；表 3 的两个勘误使用本项目第一轮的独立证书。本文关心阈值处全部奇环及其最短长度。[出版版](https://doi.org/10.4310/JOC.2013.v4.n1.a4) · [出版方原文](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864788095873026-1805864788095873026-8ba97a523d8b33da41948d3787fb627e.pdf) |
| L. R. Ford Jr.、D. R. Fulkerson，*Maximal Flow Through a Network*，1956 | 定理 1 给出单源单汇网络的最大流值等于最小割容量。本轮所用网络有限、无向、边容量全为一。增广路每次可增加整数流量，至多到有限总容量；得到的整数流可消去反向用量与循环，分解为边不相交的源汇路径。每一条终端边对应原图一段特定的两边路径。用最小割解释染色代价是该经典结果在此处的应用。[期刊原文](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/maximal-flow-through-a-network/5D6E55D3B06C4F7B1043BC1D82D40764) · [定理 1 的原文页](https://cs.yale.edu/homes/lans/readings/routing/ford-max_flow-1956.pdf#page=2) |
| B. Green、M. Sawhney，*Bounds for monochromatic solutions to $\{x+y,xy\}$*，v2 | 其原始量词为充分大的颜色数 $r$，因子满足 $x>y>2$。这里固定两色，令最小因子 $a$ 增大。本轮的长度定理需要处理有限端点、因子和的路径长度及可同时作和与积的整数。[作者预印本 v2](https://arxiv.org/abs/2511.09365v2) |
| F. Mertens 的素数倒数渐近式，及 P. Dusart，*Explicit estimates of some functions over primes* | 平台密度只使用 $\sum_{p\le x}1/p=\log\log x+B_1+o(1)$，因此在 $0<u<v$ 固定时，对数坐标区间 $[u,v]$ 的素数倒数权重收敛至 $\log(v/u)$。原文的一个强定量版本是 Dusart 定理 5.6，其范围为 $x\ge2278383$，误差绝对值至多 $0.2/(\log x)^3$。[Mertens 原刊](https://doi.org/10.1515/crll.1874.78.46) · [Dusart 原文定理 5.6](https://piyanit.nl/wp-content/uploads/2020/10/art_10.1007_s11139-016-9839-4.pdf#page=17) |
| T. Tao、J. Teräväinen，*Value patterns of multiplicative functions and related sequences*，定理 1.12 | 对每个固定的 $\gamma<e^{-1/3}$，使 $n+1,n+2,n+3$ 的最大素因子都大于 $n^\gamma$ 的起点有正下自然密度。先选 $38/59<\theta<\gamma$，再用对充分大 $n$ 有 $n^\gamma>(n+i)^\theta$，方能应用本项目的平台判据。所得结论为四个参数共用同一分支划分。[原文定理 1.12、1.13](https://arxiv.org/pdf/1904.05096#page=10) |

对算术平台还检索了幂次区间中的除数、大素因子联合分布及其密度。Ford 研究给定区间内具有除数的整数个数；Tenenbaum 给出最大的若干互异素因子的联合分布估计，并在原文中说明 Billingsley 的 Poisson–Dirichlet 极限。平台笔记只需要远离零的至多三个对数坐标，其积分有直接的 Mertens 证明。这里记录的潜在贡献是从被删除的同积见证推导具体分支平台，不主张素因子分布机制本身的优先权。[Ford 原文](https://annals.math.princeton.edu/2008/168-2/p01) · [Tenenbaum 作者修订版](https://tenenb.perso.math.cnrs.fr/PPP/Billingsley.pdf)

检索中组合使用了原作者名、原题名、两色和积阈值、同积分解、最短奇环、奇围长、奇环打包与最小割等术语，复核了原作者论文及近期和积预印本。图论中的奇环打包与覆盖有独立的丰富文献，本文按经典网络流结论给出直接归约。在已查原始资料中，未见此有限和积图全窗口的公共顶点、奇围长加性公式，或相邻参数分支平台的同一表述。此记录只支持“潜在原创”，学术优先权仍待专业核查。[公开来源总索引](INDEX.md) · [临界奇环审查](../reviews/critical-girth-manuscript.md) · [平台审查](../reviews/parameter-plateaux.md)
