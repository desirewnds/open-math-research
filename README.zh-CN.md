# 开放数学研究

**当前专题 · 两色和积阈值**  
[English](README.md) · [论文与源码](papers/README.md) · [定理索引](RESULTS.md) · [复现](verification/README.md) · [引用](CITING.md)

这是独立发起的数学研究档案，收录算术组合问题的书面证明、Lean 源码、有限证书及审查记录。第一个专题研究 Hindman–Phulara 阈值 $S(a)$。对正整数 $a$，它是使下述性质成立的最小 $N$：无论如何给 $[1,N]$ 染两种颜色，总有 $a\le x<y$，使 $x+y,xy\le N$ 且二者同色。因子 $x,y$ 自身的颜色任意。[原始问题](https://doi.org/10.4310/JOC.2013.v4.n1.a4)

## 主要结果与完整证明

当两个不同的因子和有合法的同积表示时，给它们连边。取 $a\ge32$，记包含所有不小于 $6a+30$ 的和的连通分支中最小的顶点为 $m(a)$。则

$$
S(a)=a^2\bigl(m(a)-a-1\bigr).
$$

| 主题 | 结论 | 完整证明 |
| --- | --- | --- |
| 精确阈值 | 对每个正整数 $a$，有 $a^2\mid S(a)$。当 $a\to\infty$，有 $S(a)/a^3\to1$。原表两项修正为 $S(53)=219102$、$S(54)=224532$。 | [分支公式](papers/sum-product.pdf) · [勘误](governance/ERRATA.md) |
| 余项增长 | 沿所有整数有 $(S(a)-a^3)/a^{5/2}\to\infty$。对任意固定 $\varepsilon>0$，余项至多为 $O_\varepsilon(a^{156/59+\varepsilon})$。真实增长阶仍未知。 | [下界](papers/second-order-lower-bound.pdf) · [上界与条件性改进](papers/upward-paths.pdf) |
| 临界奇环 | 当 $a\ge32$ 时，所有简单奇环在 $M=S(a)$ 都经过同一段两条边。整个 $M\le N<M+a^2$ 区间内，最短奇环长度均可确定到有界加法误差。 | [奇环定理](papers/critical-odd-cycles.pdf) |
| 相邻参数 | 将 $a$ 提升到 $a+1$ 后整个连通分支划分保持相同的参数集，下自然密度大于 44.007%。比较时两图的顶点集都取全部正整数。 | [平台定理中文证稿](problems/parameter-plateaux.md) · [英文版](topics/sum-product/plateaux.md) |

[精确定义和开放问题](topics/sum-product/README.md) · [命题、定理位置与依赖](RESULTS.md) · [论文和 LaTeX](papers/README.md)

## 验证与使用

精确阈值、平方整除以及主项极限的等价整数命题有 Lean 4.16.0 证明。完整的解析上下界、平台密度与奇围长公式有书面证明和独立 AI 审查。其中已形式化的局部结论逐项列出。有限计算有单独的输入、证书和检查器。人类同行评议与学术优先权认定仍待完成。[逐项覆盖表](verification/COVERAGE.md)

| 查阅目的 | 入口 |
| --- | --- |
| 复算证明或计算 | [干净构建与复算命令](verification/README.md) · [Lean 定义](lean/README.md) · [计算材料](experiments/README.md) · [本地实际运行](verification/RUN.md) |
| 评估归属和查新 | [原始文献及检索](sources/README.md) · [项目维护、人类与 AI 的贡献](governance/METHODS.md) |
| 引用、纠错或参与 | [引用与元数据](CITING.md) · [反馈错误和贡献方式](CONTRIBUTING.md) · [版本变更](CHANGELOG.md) · [授权范围](LICENSE.md) |

项目集体署名为 **Open Mathematics Research project**。引用已验证的数学内容请使用标签 `v0.1.0-rc.1`。GitHub 维护者为 **desirewnds**。项目代码采用 MIT，文稿采用 CC BY 4.0。[在 Issues 报告错误](https://github.com/desirewnds/open-math-research/issues) · [许可范围](LICENSE.md) · [勘误](governance/ERRATA.md) · [发布记录](governance/RELEASE.md)
