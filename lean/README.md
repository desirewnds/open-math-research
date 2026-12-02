# 有限两色和积阈值的 Lean 验证

工具链固定为 **Lean 4.16.0**，只使用此发行版自带的库。许可证与下载信息见[官方发行页](https://github.com/leanprover/lean4/releases/tag/v4.16.0)，所用二进制包的 SHA-256 见[版本日志](toolchain.log)。

新候选版从仓库根目录运行 `python tools/check_lean.py`，逐项检查公理列表。沿用下方 PowerShell 接口重建时，新日志写入 `.build/clean-build.log`，历史审计保留在本目录。[英文复现说明](../verification/README.md)

## 数学命题与源码

令 $S(a)$ 为原论文的两色阈值。颜色是 `Bool`，`Point N` 的元素携带 $1\le n\le N$ 的证明。命题 `Forces a N` 量化每个 $[1,N]$ 的染色，要求存在 $a\le x<y$，使 $x+y,xy$ 都在该区间并且同色。$x,y$ 自身的颜色可以任取。`FirstForcing a M` 断言 $M$ 满足该命题且不大于任何其他满足它的端点。两套有限证明的定义使用不同方式携带区间成员证明，`sameFiniteProblem` 对同一个染色和同一对因子给出了双向转换，无公理依赖。[原始定义，刊页 81](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864788095873026-1805864788095873026-8ba97a523d8b33da41948d3787fb627e.pdf) · [有限区间定义](SumProduct.lean) · [最小端点及分支定义](ComponentThreshold.lean)

| 数学结论 | 实际受内核检查的声明 |
|---|---|
| 对每个正整数，最小端点存在且被 $a^2$ 整除。对每个 $a\ge3$，最小端点不超过 $2a^3$ | [ResearchResults](ResearchResults.lean) 中的 `exact_multiple`、`square_divides_first_threshold` 和 `first_threshold_le_twice_cube` |
| 对 $a\ge32$，$S(a)=a^2(m-a-1)$。$m$ 是同积图中包含所有充分大整数的连通分支的最小元 | [ComponentThreshold](ComponentThreshold.lean) 中的 `tail_in_K`、`first_exists`、`exact_threshold`。阈值结论是对**每个** $N$ 的双向蕴含。长度零的路径及同一和的自环均不影响分支 |
| $1\le a\le31$ 的每一个精确端点，以及 $S(53)=219102$、$S(54)=224532$ | [SmallThresholds](SmallThresholds.lean) 的 `small_exact`、`small_threshold`；[FiniteCorrections](FiniteCorrections.lean) 的 `interval53`、`interval54`。上界检查有整数因子见证的奇环，下界对显式着色证明普遍无单色边 |
| 通过保持乘积的重新分解，两个和在适当区间内可以相差 $q^2-p^2$，$q=p+1$ | [SumProduct](SumProduct.lean) 的 `factor_swap`、`representation`、`finite_period`、`finite_forces_at_multiples` |
| $S(a)/a^3\to1$ | [Growth](Growth.lean) 中的 `eventual_ratio_bounds`。对每个正整数 $d$，存在 $A$ 使所有 $a\ge A$ 的最小端点 $M$ 满足 $a^3\le M$ 且 $dM\le(d+1)a^3$。由于已证端点存在，这正是所述极限的整数量词形式 |
| $a\ge32$ 时的精细上下界 | [SecondaryLower](SecondaryLower.lean) 的 `first_forcing_lower` 将 $d^2\le4a$ 转化为 $a^2(a+d)\le S(a)$。[SecondaryUpper](SecondaryUpper.lean) 的 `secondary_upper_exists` 给出 $2p^3\le a<2(p+1)^3$ 及 $S(a)\le a^3+a^2(3p^2+8p+4)$ |

在下界式取 $d=\lfloor2\sqrt a\rfloor$。在上界式利用 $p\le(a/2)^{1/3}$，得到论文中的实数幂上界，首个误差项为 $3\,2^{-2/3}a^{8/3}$。Lean 核验的是上述整数不等式和极限的整数量词式；把根式、取整和大 $O$ 排成实分析记号的步骤写在[手稿](../papers/sum-product.tex)中。

## 复现与可信边界

第四轮的 [CriticalCore](CriticalCore.lean) 从规范染色和原始有限因子对出发，给出阈值处唯一同色边、整个 $N<M+a^2$ 区间的同色判据、每个活跃乘积作为和与作为积时的唯一邻点。十条关键声明的单模块日志与全项目从空目录的构建记录均已存档。[语义核对及精确量词](../reviews/critical-core-lean.md) · [单模块内核日志](critical-core-kernel.log)

[GirthProjection](GirthProjection.lean) 在原图中按边计长，允许重复顶点，要求路径上的边在规范染色中全都换色。三项声明分别为到指定大小前的同积投影、$j$ 次同积步的整数增长界 $aC^{2^j}$、以及两段下界可以相加。具体地，令 $R=R_i\ge M$，取 $B=\lceil2\sqrt M\rceil$；在 $H\le B\le a(a+1)$、$B\le R$ 时有 $(B-1)^2<4R$。若 $L$ 是从 $m$ 逃至 $H$ 的任一路径所需步数的下界，则对每一条从 $m$ 到 $R$、长 $n$ 且逐边换色的原图步行，存在 $j$ 使 $2(L+j)\le n$ 且 $B\le a\,49^{2^j}$。常数 49 由整数估计得来，足以给出与正文常数 14 相同的对数项。提取简单奇环、反向构造短路径以及最终的实对数渐近式保留书面证明等级。[路径语义核对](../reviews/girth-projection-lean.md) · [干净构建、公理与哈希](clean-build.log)

[PathDistance](PathDistance.lean) 保留同积图中路径的边数。`path_iff_walk` 将这种表示与分支公式使用的可达关系双向对应。`reciprocal_walk` 以自然数交叉相乘检查每步倒数下降量的总和，允许回退、绕行和重复顶点。`to_tail_lower` 给出从 $2a+D$ 到任何 $t\ge6a$ 的 $n$ 步路径均满足 $3a\le nD$，假设 $a\ge1,\ D\le a$。距离上界所需的短除数存在定理保留书面证明等级。[清洁构建与公理审计](clean-build.log)

第三轮加入 [UpwardPath](UpwardPath.lean)。`upward_edge` 从余数、余量及严格性条件构造一条上升边，`quadruple_edge` 构造 $4k$ 到 $4k+8r$ 的实际同积边。`finite_escape` 允许最后一步越过目标整数，`forcing_upper` 将每点的整数证书接回原始有限染色定义。每点证书的解析存在性和 Chan 猜想的条件转移见书面证明。[上升模块公理日志](upward-path-kernel.log) · [从空目录构建](clean-build.log)

第二轮加入了 [LayerBarrier](LayerBarrier.lean) 与 [WindowBarrier](WindowBarrier.lean)。前者的 `forcing_lower_of_empty_cut` 对 $a\ge2,\ a\le l<a(a+1)$ 直接从空切口构造避免染色，推出每个强迫端点 $N\ge a^2(l-a)$。证明仅使用第一轮的有限染色引理。该文件还证明同积跨边的正整数参数表示和最大跳长。后者的 `many_products` 给出下述有限单射。若分支最小和不超过 $2a+D$，区间 $[2a+D,2a+2D]$ 在已连通尾部起点以下，且 $D^2\le aK$，则每隔 $K+1$ 取一个切口可以对应到互不相同的乘积。每个乘积的两因子均不超过 $4D$，乘积距两倍切口至多 $K$。新手稿的素因子分布、Shiu–Ford 估计与实数极限保留独立数学审查等级 L3。[切口模块日志](layer-barrier-kernel.log) · [窗口单射日志](window-barrier-kernel.log)

在安装固定版 Lean 的计算机上，进入本目录运行 `lake -v build`。默认目标包含表中全部模块和公理审计。项目没有外部 Lake 依赖，编译参数设为 `--trust=0`。Windows 上可用以下命令从空目录复现，全程只复制当前源码和三个配置文件，无须预先生成任何本项目的 `.olean`。

```powershell
./verify.ps1 -LeanBin '你的 Lean 4.16.0 目录\bin'
```

[完整构建日志](clean-build.log)记录每个输入的 SHA-256、实际编译命令、定理签名、公理列表和退出码。有限枚举由内核化简核验。小参数的两项批量枚举和 $a=53,54$ 的两项矩形枚举均无公理依赖。合并后的全称定理依赖 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。本项目各主要定理的传递公理列表没有自定义公理。复核仍信任官方 Lean 内核、基础库以及运行它们的系统。[有限勘误审计](finite-audit.log) · [小参数审计](small-audit.log) · [一般公式审计](component-kernel.log) · [渐近定理审计](growth-audit.log)
