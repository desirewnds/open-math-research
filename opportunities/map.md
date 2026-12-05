# 数学研究机会地图

核对日期为 2026 年 12 月 2 日。上游资料固定在提交 `3344da59991ed94f9ba711217b29c1d760badfa6`。[版本与来源核查](../sources/INDEX.md)

## 164　从保持乘积的变换到精确阈值

上游主定理的参数是任意整数 $r,m\ge1$、实数 $R\ge2,D\ge1$。对正整数的任意 $r$ 色着色，手稿主张能取 $a_1<\cdots<a_m$，使所有非空子集的和与积为同一种颜色，并有 $a_1>R$、$a_d>R(\sum_{k<d}a_k+\prod_{k<d}a_k)^D$。第二节的有限区间推论还允许指定所有 $a_j$ 被某个正整数整除，利用紧致性得到区间存在，未给出长度的数值界。[原始定理](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/01_introduction.tex) · [有限区间推论](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/02_framework.tex)

证明先用 Ramsey 选择及有限和定理获得同色的块乘积，再用预测原理处理相应和的颜色，最后在不同尺度上对齐。第八节的更新式给前面的变量分别乘 $k^{p_\ell}$，给目标块的枢轴乘 $k^{-\sum_{\ell\in T_0}p_\ell}$；两组指数之和为零，所以目标块的乘积严格保持。拼接估计与多项式再现属于上游的深层依赖。我们的迁移只取能重新证明的部分：交换整数因子使积精确不动，跟踪两种分解的和。两色时两个和都必须避开同一乘积的颜色，从而获得确定的等式。三个颜色时这一步已失效。[对齐变换的原始 TeX](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/build/sections/08_alignment.tex)

Hindman–Phulara 的有限问题同时包含了严格的数值端点、双色约束以及对因子下限的依赖，已有表 3 也允许主动反驳候选证明。最初的缺口是区分哪些换因子路径能在给定端点内使用，以及如何同时给出端点前的着色。现在两者已通过有界同积路径和活跃和着色接合。自然语言结论、数值勘误、形式化范围分别记录。[问题档案](../problems/hindman-phulara.md) · [手稿](../papers/sum-product.tex) · [当前核验状态](../RESEARCH_STATE.md)

后续的二阶问题还建立了与乘法表分布的联系。任意同积边的两个端点之和也是一个有两个受限因子的整数。估计短区间里这类乘积的数目，就能找到没有边跨越的整数切口，再从切口构造阈值前的染色。由此得到 $(S(a)-a^3)/a^{5/2}\to+\infty$ 以及定量下界。[二阶增长档案](../problems/second-order.md) · [解析数论来源](../sources/multiplication-table.md)
