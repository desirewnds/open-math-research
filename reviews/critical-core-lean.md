# 临界同色边与乘积顶点的邻点

令 $a\ge32$，$m$ 为含 $H(a)=6a+30$ 的同积分支的最小和，$m=a+k+1$，$M=a^2k$，$v=a(k+1)$。`CriticalCore` 直接调用已有的 `Component.Represents`、`Component.K` 和 `Component.cutColour`。`Edge a N s P` 要求 $(s,P)$ 可由严格因子对表示，并要求 $s,P\in[1,N]$。这里的有向记号始终先写和，再写积。[Lean 源码](../lean/CriticalCore.lean)

| 已核验的声明 | 结论 |
| --- | --- |
| `unique_monochromatic_edge` | 在 $N=M$，$(s,P)$ 是规范染色的同色原图边，当且仅当 $(s,P)=(m,v)$。 |
| `critical_neighbour_roles`、`critical_neighbours` | $m<v<M$。作为积，$v$ 的邻接和只有 $m$；作为和，$v$ 的邻接积只有 $M$。 |
| `first_band_iff` | 对 $N<M+a^2$ 的每条原图边，规范染色同色，当且仅当 $s=m$ 且 $a(P-a)\le N$。 |
| `first_band_neighbour_roles`、`first_band_neighbours` | 对这个区间中任意规范同色边的乘积 $P$，其所有合法因子分解的和均为 $m$。以 $P$ 为和的有限图边只有通往 $R=a(P-a)$ 的一条，且 $m<P<R$。 |

若 $P$ 只能作积，所有给出它的和属于同一分支，故规范染色给它们与 $P$ 不同的颜色。若 $P$ 同时能作和，则 $P\ge a(a+1)\ge H(a)$，其规范颜色为 $1$。因此边同色恰要求 $s\in K$ 且 $P$ 能作活跃和。此时 $P>2a$，最小的下一积由 $(a,P-a)$ 达到，等于 $a(P-a)$。将已有 `overlap` 用于 $N<a^2(k+1)$ 得 $s\le m$，最小性补出 $s=m$。在 $N=M$，两次最小积不等式给出 $P=a(k+1)$。

对整个窗口，另一个乘积表示 $P=x'y'$ 的和通过公共积也在 $K$，再用同一 `overlap` 得该和等于 $m$。如果以 $P$ 为和的一组因子的较小者至少为 $a+1$，其积至少为

\[
(a+1)(P-a-1)=a(P-a)+(P-2a-1).
\]

已有的初始和隔离引理给出 $m>2a+4$，故 $P\ge a(k+1)\ge a(a+5)$，从而 $P-2a-1>a^2$。又有 $a(P-a)\ge M$，所以第二种积超过窗口上端。两个角色的唯一性由此得到。

**复核。** 在 `lean` 目录运行 `lake -v build +CriticalCore:olean`。项目固定 Lean 4.16.0，Lake 传入 `--trust=0`。单独从来源文件生成 `.olean` 也已实际成功；十条公理审计只列出 `propext`、`Quot.sound` 和经典结论需要的 `Classical.choice`。本模块的结论针对指定的规范染色，奇环长度的估计另有论证。[单模块 Lake 日志](../lean/critical-core-lake.log) · [源码签名与内核日志](../lean/critical-core-kernel.log)
