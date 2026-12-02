# 固定因子比的无界路径门槛

在同积因子和图中固定互素整数 $1\le p<q$，只取由 $(pd,qe)$ 与 $(qd,pe)$ 提供的边，两个因子对都须严格且所有因子至少为 $a$。写 $h=\lceil a/p\rceil$。

**命题。** 从任何 $n<(p+q)h+p^2$ 出发，该子图的连通分支至多有两个顶点。对于 $q=p+1$ 且 $h>p(p+1)$，等号处确有无界路径。

四个因子的下界等价于 $d,e\ge h$。写 $d=h+i$、$e=h+j$、$k=i+j$、$u=q-p$。扣掉基数 $(p+q)h$ 后，第 $k$ 层给出的顶点为

\[
  x=pk+uj,\qquad 0\le j\le k.
\]

换因子对应 $j\mapsto k-j$。同一层内，每个顶点至多只有一个邻点。若它属于另一层 $k'$，则 $pk\equiv pk'\pmod u$。由于 $\gcd(p,u)=1$，两层指标也模 $u$ 同余。对 $k<p$ 有 $qk<p(k+u)$，所以该层与所有更高的同余层不交。对较低的同余层应用同一不等式即可排除相交。凡 $x<p^2$，可出现的层都满足 $k<p$；其邻点同样被限制在该层。基数之下没有边。施加原来的严格因子条件只会删去其中某些反射。

在邻比 $q=p+1$ 时，已核查的连续两次换因子把 $(2p+1)d+p^2$ 接到 $(2p+1)(d+1)+p^2$。当 $d\ge h>p(p+1)$ 时各因子对严格，迭代即可达到任意远的顶点。由此，固定单一约分比率的无界路径起点满足

\[
 n\ge (p+q)h+p^2\ge 2a+\frac ap+p^2\ge 2a+3\,2^{-2/3}a^{2/3}.
\]

取 $p\sim(a/2)^{1/3}$ 的邻比给出相同的首项常数。此定理的量词允许沿路径任意变换 $d,e$ 和反射方向。混用两个以上约分比率时，层号不再受同一个同余条件控制，故该证明仅给单比子图的限制。

**整数核对。** 以下 Python 3 枚举在放宽严格性的反射图上检查了 300 个约分比率、162279 个平移后的起点。枚举上限足以覆盖每个待测起点及其可能的邻点，后者最大为 $q(p-1)$。该枚举供复核层端点，命题由上面的全称论证得到。

```python
from collections import defaultdict
from math import gcd

ratios = vertices = 0
for p in range(1, 41):
    for u in range(1, 13):
        if gcd(p, u) != 1:
            continue
        ratios += 1
        q = p + u
        neighbors = defaultdict(set)
        for k in range(q * (p - 1) // p + 1):
            for j in range(k + 1):
                x, y = p*k + u*j, q*k - u*j
                if x != y:
                    neighbors[x].add(y)
        for x in range(p*p):
            assert len(neighbors[x]) <= 1
            assert all(len(neighbors[y]) <= 1 for y in neighbors[x])
            vertices += 1
print(ratios, vertices)
```
