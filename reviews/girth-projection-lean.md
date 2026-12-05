# 奇环长度下界的 Lean 语义核对

`project`、`iterated_scale` 和 `two_ranges` 给出了手稿奇环长度下界所需的整数不等式。它们适用于整个窗口 \(M\le N<M+a^2\) 中的每个简单奇环。应用时，`project` 中名为 `M` 的形参取该环对应的终点 \(R_i=a(P_i-a)\)，它可以大于手稿的临界值 \(M=S(a)\)。[Lean 源码](../lean/GirthProjection.lean) · [手稿的长度下界](../history/reviewed/papers/critical-odd-cycles.tex#L161)

## 从简单奇环得到逐边异色的游走

设环长为 \(g\)。二着色在闭环上的变色次数为偶数，故奇环用了奇数条同色边。所有同色边都经过 \(m\)，简单环在 \(m\) 处只用两条边，故恰用一条同色边 \(mP_i\)。由于 \(P_i\) 的邻点恰是 \(m,R_i\)，删除两边段 \(m,P_i,R_i\) 后得到一条从 \(m\) 到 \(R_i\) 的简单路，长度 \(n=g-2\)，每条边都变色。按此方向逐边应用 `ProperWalk.step` 就满足 `project` 的输入。`ProperWalk` 本身允许重复顶点，投影得到的同积游走也允许重复顶点。由简单奇环删边的步骤使用手稿的分支推论，三个 Lean 定理没有形式化这个环路对应。[分支推论](../history/reviewed/papers/critical-odd-cycles.tex#L124) · [同色边及其邻点](../lean/CriticalCore.lean#L177) · [游走定义](../lean/GirthProjection.lean#L9)

## 整数切口的严格不等式

取 \(B=\lceil 2\sqrt M\rceil=1+\lfloor\sqrt{4M-1}\rfloor\)。这是达到手稿实数切口的最小整数。对所有 \(a\ge32\)，已有参数界给出 \(H=6a+30\le7a\)、\(a\le k\le H-a-1\le6a\)，从而 \(a^3\le M=a^2k\le6a^3\)，且 \(R_i\ge M\)。四个输入条件逐项成立。[手稿参数](../history/reviewed/papers/critical-odd-cycles.tex#L45) · [定理前提](../lean/GirthProjection.lean#L136)

| Lean 条件 | 对手稿参数的验证 |
| --- | --- |
| \(H\le B\) | \(H^2\le49a^2\le4a^3\le4M\)。 |
| \(B\le a(a+1)\) | \(4M\le24a^3\le a^4\)，所以 \(B\le a^2\)。 |
| \(B\le R_i\) | \(M\ge4\)，所以 \(2\sqrt M\le M\)，取整后 \(B\le M\le R_i\)。 |
| \((B-1)^2<4R_i\) | \(0\le B-1<2\sqrt M\)，故 \((B-1)^2<4M\le4R_i\)。即使 \(4M\) 为完全平方，严格号也成立。若取 \(\lfloor2\sqrt M\rfloor+1\)，在完全平方且 \(R_i=M\) 时会得到等号。 |

## 计步与增长

`project` 从 \(K\) 中的和 \(s<B\) 开始。它小于最小允许积 \(a(a+1)\)，故下一顶点为积 \(P\)。此时 \(4P\le s^2\le(B-1)^2<4R_i\)，不会停在终点。若 \(P\) 也是活跃和，则 \(P\ge a(a+1)\ge H\) 使其属于 \(K\)，边 \(sP\) 就会同色。于是下一条边回到 \(P\) 的某个因子和，这个和仍在 \(K\)。递归直至首次遇到至少为 \(B\) 的**因子和**，所得 \(q\) 个同积步满足 \(2q\le n\)，且各步使用的积均不超过 \(N\)。中途的积本身可以更早超过 \(B\)。[投影证明](../lean/GirthProjection.lean#L44)

`iterated_scale` 中的形参 `B` 是无量纲倍率，记作 \(C\)。从 \(s\le aC\) 出发，经任意 \(j\) 个同积步，到达的和满足 \(t\le aC^{2^j}\)。它逐步使用 \(a s'\le2P\) 及 \(4P\le s^2\)，也适用于后退步。`two_ranges` 将**同一条**投影游走在首次达到 \(H\) 处分成 \(i+j=q\) 两段。忽略积上限并删去重复，即得前段长度 \(i\ge L=\operatorname{dist}_{E_a}(m,[H,\infty))\)。首次入尾的和至多 \(49a\)，因为之前的和小于 \(H\le7a\)，若从 \(m=H\) 起步也满足此界。手稿用更紧的 \(14a\)，这只改变最终加法常数。[逐步增长](../lean/GirthProjection.lean#L95) · [同一游走的分段](../lean/GirthProjection.lean#L116)

因此存在同一个 \(j\) 使 \(2(L+j)\le g-2\) 且 \(2\sqrt a\le B/a\le49^{2^j}\)。取自然对数得到 \(2^j\ln49\ge\tfrac12\ln a\)，还原所删两边即给出 \(g\ge2L+2\log_2\ln a-2\log_2(\ln49)\)。这个常数与 \(a,N,i\) 无关。Lean 核查到 `two_ranges` 的整数结论。实数取整、对数换算和简单环删边在本核对中以数学论证完成。[整数结论](../lean/GirthProjection.lean#L136)

使用 Lean 4.16.0 对工作区原源码独立执行 `lean --trust=0 GirthProjection.lean`，退出码为 0。`#print axioms` 显示 `iterated_scale` 依赖 `propext`、`Quot.sound`，另外两个定理还依赖 `Classical.choice`。源码 SHA-256 为 `506a544afb971ad9f01670521d2b93e4bfbb4c811c516a1db3d8168441ad36b3`，与已有干净构建记录一致。[构建与公理记录](../lean/clean-build.log#L365)
