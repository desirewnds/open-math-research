# 向上路径、指数对和短区间除子假设的独立审查

审查者为独立上下文中的 Codex AI。本文以 \(a\ge32\)、全部 \(s\ge6a+30\) 属于同积分支 \(K\)、\(m=\min K\) 和 \(S(a)=a^2(m-a-1)\) 为已知，重新核算送审论证及其文献输入。人类同行评审尚待进行。

**结论。** 若倒数相位的指数对 \((\kappa,\ell)\) 给出精确幂界，则

\[
 m-2a\ll a^\theta,\qquad
 \theta=\frac{1+\kappa+\ell}{2+\kappa+\ell}.
\]

经典对 \((1/6,2/3)\) 给 \(11/17\)。Bourgain 的定理给 \(38/59+\varepsilon\)，其中任意 \(\varepsilon>0\) 可预先固定。短区间除子假设独立推出 \(m-2a\ll a^{\max(1-\alpha,\alpha+\beta)}\)。Chan 猜想 2 中 \(\alpha=1/2\)、除子尺度常数为 \(1/2,1\) 的单个情形便蕴含 \(S(a)-a^3\ll_\varepsilon a^{5/2+\varepsilon}\)。有一处端点需要注意：普通 Erdős–Turán 偏差估计在 \(\kappa=0\) 的谐和求和会损失对数。下文给出可覆盖该端点的单区间论证。

## 单条边及取整

对正整数 \(p,t,u,v\)，两组因子为 \(((p+u)t,p(t+v))\) 与 \((pt,(p+u)(t+v))\)。其乘积相等，其和分别为 \(s=2pt+ut+pv\) 和 \(s+uv\)。只要 \(pt\ge a,\ pv>ut\)，所有因子都至少为 \(a\)，内外两组均满足严格次序，且两因子对不同。此处使用无限和值图，故构造边时只需保证因子合法。

设 \(D=s-2a,\ C a^\theta\le D\le20a^{2/3},\ P=128a/D\)。选奇数 \(2P<d\le4P\) 并令 \(p=(d-1)/2\)。若整数余数 \(v=(-2s\bmod d)\) 满足

\[
 \frac{D}{32P^2}<\frac vd<\frac{D}{16P^2},
\]

则 \(t=(s-pv)/d\) 是整数，因为 \(-2p\equiv1\bmod d\)。目标区间的右端至多 \(20^3/(16\cdot128^2)<1\)。对充分大 \(a\)，\(P\to\infty,\ D\le a\)，从而

\[
 D/32<pv<D/2,\qquad
 0<t\le\frac{2a+D}{2P}\le\frac{3D}{256}<D/32 .
\]

由 \(t+pv<D\) 得 \(2pt=s-(t+pv)>2a\)。取 \(u=1\)，即获得 \(s\to s+v\) 的严格上升边。

## 倒数相位及 \(\kappa=0\) 端点

写 \(e(x)=\exp(2\pi\mathrm ix)\)，假设对 \(Y\ge M^2\) 有 \(\sum_{M<n\le2M}e(Y/n)\ll(Y/M^2)^\kappa M^\ell\)，且 \(0\le\kappa<1,\ 1/2\le\ell\le1\)。在上段范围，\(\theta>1/2\) 使 \((2P)^2\ll a^{2-2\theta}=o(a)\)，即使最低频率也可用此界。奇分母频率和等于完整区间和减去偶分母之和，分别是 \(M=2P,\ Y=2hs\) 和 \(M=P,\ Y=hs\) 上的倒数相位，负相位取共轭即可。奇分母的个数为 \(P+O(1)\)。归一化后，第 \(h\) 个频率的绝对值至多为常数乘

\[
 A h^\kappa,\qquad A=(a/P^2)^\kappa P^{\ell-1}.
\]

当 \(\kappa>0\) 时，普通 Erdős–Turán 不等式给 \(O(H^{-1}+AH^\kappa)\)，取合适的 \(H\) 即得 \(O(A^{1/(1+\kappa)})\) 偏差。若 \(\kappa=0\)，同样的绝对值求和只给 \(O(H^{-1}+A\log(2H))\)。要保证特定区间有样本，可直接在长为 \(\lambda=D/(32P^2)\) 的目标区间上放置周期三角函数，区间端点取零、中点取一。它的均值为 \(\lambda/2\)，非零傅里叶系数至多为 \(O(\lambda\min(1,(|h|\lambda)^{-2}))\)。对所有 \(0\le\kappa<1\) 用上面的频率界求和，样本平均与均值之差至多 \(O(A\lambda^{-\kappa})\)。故只需 \(\lambda^{1+\kappa}\) 大于 \(A\) 的充分大常数倍，就可在开区间内取到 \(d\)。Chan 第 6 节引理 1 的有限频率区间判据也可直接得到同一结论。[Chan 的区间判据](https://arxiv.org/pdf/0709.2723#page=7)

参数的精确比较为

\[
 \frac{\lambda^{1+\kappa}}A
 =\frac{D^{2+\kappa+\ell}}
 {32^{1+\kappa}128^{1+\ell}a^{1+\kappa+\ell}} .
\]

当 \(D\ge C a^\theta\)，取 \(C\) 足够大即可。若 \(\theta\ge2/3\)，下段的大 \(D\) 构造本身已足以给出所称上界。

经典的 \((1/6,2/3)\) 在此倒数相位上可用无 \(\varepsilon\) 的导数估计。对 \(M^2\le Y\le M^{5/2}\)，二阶导数界 \(O(\sqrt{Y/M}+M^{3/2}/\sqrt Y)\) 足以得到 \(O(Y^{1/6}M^{1/3})\)。对 \(M^{5/2}\le Y\le M^4\)，取 \(\lambda_3\asymp Y/M^4\)，三阶导数界 \(O(M\lambda_3^{1/6}+M^{1/2}\lambda_3^{-1/6})\) 给出同一结论。对 \(Y>M^4\) 用平凡界 \(O(M)\)。Bourgain 定理 6 的两坐标为 \(13/84+\eta,\ 55/84+\eta\)，对每个 \(\eta>0\) 成立。用 \(\eta\) 足够小得到 \(m-2a\ll_\varepsilon a^{38/59+\varepsilon}\)，即 \(S(a)-a^3\ll_\varepsilon a^{156/59+\varepsilon}\)。[Bourgain 定理 6](https://arxiv.org/pdf/1408.5794#page=20) · [二阶与三阶导数估计](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf#page=1)

## 大 \(D\) 的拼接

若 \(D\ge20a^{2/3}\)，令 \(p=\lceil a^{1/3}\rceil\)，取最小整数 \(t\ge a/p\) 满足 \(t\equiv s\bmod p\)，再设 \(pv=s-(2p+1)t\)。这些数都是整数，且 \(pt\ge a\)。由 \(t<a/p+p\)，

\[
 (2p+2)t < 2a+2a/p+2p^2+2p < 2a+20a^{2/3}\le s .
\]

最后一个严格上界可令 \(w=a^{1/3}\ge1\)，用 \(p\le w+1\) 将额外项估为 \(4w^2+6w+4<20w^2\)。故 \(pv>t>0\)，仍有 \(u=1\) 的上升边。两种构造的区间在端点重叠。任何达到起始阈值的和值均可沿严格递增的整数路径到达 \(6a+30\) 以上。初始和值向上取整只增加常数。

## 左侧短区间除子的条件转移

固定 \(0<\alpha\le1/2,\ \beta>0\)，假设每个充分大的整数 \(X\) 都有 \(X-X^\beta\le n\le X\) 和 \(X^\alpha/2\le d\le X^\alpha\) 满足 \(d\mid n\)。设 \(s=4k=2a+D\)，其中

\[
 C\max(a^{1-\alpha},a^{\alpha+\beta})\le D\le20a^{2/3}.
\]

置 \(Q=a^\alpha,\ X=\lfloor k+D/(128Q)\rfloor\)。有 \(X\sim a/2\)，可写 \(n=db=k+r\)。对充分大 \(a\) 及足够大的固定 \(C\)，

\[
 Q/6\le d\le2Q,\qquad
 D/(256Q)\le r\le D/(128Q),\qquad
 a/(4Q)\le b\le6a/Q .
\]

其中 \(r\ge D/(128Q)-1-X^\beta\)，故向下取整和 \(n\) 在左端点处的情形均已覆盖。令 \(p=2d-1,\ t=b-2r,\ u=2,\ v=4r\)。因为 \(D=o(a)\)，有 \(t>0\)。又

\[
 4pr\ge D/384,\qquad 2t\le12a/Q,\qquad 4pr\le D/8 .
\]

可以一次选 \(C\) 足够大，使 \(4pr>2t\) 且 \(2t+4pr\le D\)。内侧之和确为

\[
 (2p+2)t+4pr=4d(b-2r)+4(2d-1)r=4(db-r)=s .
\]

于是 \(2pt=s-(2t+4pr)\ge2a\)。外侧和为 \(s+8r>s\)，仍可被 4 整除。迭代时，只要尚在中间范围，便始终满足构造的同余条件。一旦越过 \(20a^{2/3}\) 可改用对所有和值适用的大 \(D\) 构造，越过 \(6a+30\) 时已经到达 \(K\)。选择阈值以上第一个 4 的倍数只需不足 4 的调整。若中间范围为空，大 \(D\) 构造本身已给所求幂界。

Chan 的《Finding Almost Squares III》第 6 节问题 1 明确规定左侧闭区间 \([X-L,X]\)，以及 \(0<\alpha\le1/2,\ 0<c_1<c_2\le1\)。猜想 2 允许每个预先指定的 \(\beta>0\) 取 \(L=X^\beta\)。因此只需 \((\alpha,c_1,c_2)=(1/2,1/2,1)\)，即可得到每个 \(\varepsilon>0\) 的 \(m-2a\ll_\varepsilon a^{1/2+\varepsilon}\)。这保留了正的 \(\varepsilon\) 和相应常数的依赖。[Chan 问题 1 与猜想 2](https://arxiv.org/pdf/0709.2723#page=7)

同页命题 1 提供无条件交叉核验。对指数对 \((\kappa,\ell)\)，该命题允许 \(\beta=(\kappa+\alpha(\ell-\kappa))/(1+\kappa)+\varepsilon\)。取 \(\alpha=1/(2+\kappa+\ell)\)，有 \(1-\alpha=\alpha+\beta-\varepsilon=\theta\)。所以仅把已发表命题代入上述四倍数转移，也能推出 \(m-2a\ll_\varepsilon a^{\theta+\varepsilon}\)。直接奇分母构造额外覆盖阈值以上的每一个和值，并能保留精确输入的端点。[Chan 命题 1](https://arxiv.org/pdf/0709.2723#page=7)

## 到尾部的最短距离

另行核查了手稿中的图定义。\(G_a\) 的一条边连接同一乘积的两个和值，每步计作一条边。对固定 \(\varepsilon>0\) 及 \(C_\varepsilon a^{38/59+\varepsilon}\le D=s-2a\le a\)，从 \(s\) 到 \([H,\infty)\)、\(H=6a+30\) 的无向图距离确实为 \(\asymp a/D\)。

对较小 \(D\)，奇分母构造给 \(pv>D/32,\ p\le2P\)，于是增加量 \(v>D^2/(8192a)\)。对 \(20a^{2/3}\le D\le5a\)，改取 \(p=\lceil4a/D\rceil\)，仍取上段的最小 \(t\) 及同一个 \(v\)。因 \(p\le9a/D,\ 20^3>81\cdot64\)，有 \(p^2\le D/64\)。于是 \(pt<a+p^2,\ t<a/p+p\le17D/64\)，所以 \(pv>D-2p^2-t\ge45D/64>t\)。步幅满足 \(v>D^2/(18a)\)。首次到达 \(H\) 之前始终有 \(D<4a+30\le5a\)。取 \(c=1/8192\)，每次构造的势差至少为

\[
 \frac1D-\frac1{D+v}\ \ge\ \frac{c}{a(1+cD/a)}
 \ \ge\ \frac{c}{a(1+5c)} .
\]

将势差相加即得距离上界。每步的见证乘积至多为出发和值平方的四分之一，因而小于 \(H^2/4\)，最后一条越过 \(H\) 的边也满足这个界。

任一上升边 \(s\to s+j\) 的见证积介于 \(a(s+j-a)\) 与 \(s^2/4\) 之间，所以 \(j\le D^2/(4a)\)，每步势差至多为 \(1/(4a)\)。下降边的势差为负，所有点均有 \(D\ge1\)。设初值为 \(D_0\le a\)，终值 \(D'\ge4a+30\)。任一双向路径的长度至少为 \(4a(1/D_0-1/D')\ge 3a/D_0\)。这也排除了先下降、再绕行以缩短路径的可能。
