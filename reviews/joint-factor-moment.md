# 联合素因子矩与全参数下界的独立审查

审查日期为 2026-12-02。审查者为独立上下文中的 Codex AI。本文从两个带整除条件的因子计数重新推导，审查采用解析证明。人类同行评审尚待进行。

**结论。** 分层 Bonferroni 截断有效，联合矩使全部充分大整数 \(a\) 的下界具有 \((\log a)^{\delta_F/2}\) 因子。送审的分母 \((\log\log a)^{1/2}\) 成立。将两类尾部的分界稍微下移，还可得到

\[
 \frac{m(a)-2a}{\sqrt a}\ \gg\
 \frac{(\log a)^{\delta_F/2}}{(\log\log a)^\gamma},\qquad
 \delta_F=1-\frac{1+\log\log2}{\log2},\qquad
 \gamma=\frac{\log(1/\log2)}{2\log2}.
\]

由 \(S(a)=a^2(m(a)-a-1)\)，左端也可以换成 \((S(a)-a^3)/a^{5/2}\)，两者相差 \(1/\sqrt a\)。各处对数均为自然对数。

## 双边整除的格点数

用 \(X\) 表示乘积区间的左端点，\(J=(X,X+H]\)。本证明只需 \(H\asymp T\sqrt X,\ 1\le T\ll(\log X)^{1/4}\)。考虑 \(U<d\le2U\)，其中 \(\sqrt X/(\log X)^{O(1)}\ll U\ll\sqrt X(\log X)^{O(1)}\)，这里对数幂有预先固定的上界。给定正整数 \(A,B\)，令 \(V=U/A,\ Y=X/(AB),\ Y'=(X+H)/(AB)\)。满足 \(A\mid d,\ B\mid e,\ de\in J\) 的有序对数恰为

\[
 \sum_{V<i\le2V}\left(\lfloor Y'/i\rfloor-\lfloor Y/i\rfloor\right).
\]

此式允许 \(A,B\) 有公因子。写 \(\psi(t)=\{t\}-1/2\)。Erdős–Turán 不等式控制 \(\{Y/i\}\) 的区间偏差，对分布函数在 \([0,1]\) 上积分即可控制 \(\sum\psi(Y/i)\)。对 \(i\in(V,2V]\)，相位 \(hY/i\) 的二阶导数与 \(hY/V^3\) 同阶。van der Corput 二阶导数估计给出

\[
 \left|\sum_{V<i\le2V}e^{2\pi\mathrm ihY/i}\right|
 \ll \sqrt{hY/V}+\frac{V^{3/2}}{\sqrt{hY}} .
\]

将右式按 \(1/h\) 从 1 加至 \(M\)，再加上 Erdős–Turán 的余项 \(O(V/M)\)，合计为 \(O(V/M+\sqrt{MY/V}+V^{3/2}/\sqrt Y)\)。取 \(M=\lfloor V/Y^{1/3}\rfloor\)，当 \(V\ge Y^{1/3}\) 时得到 \(O(Y^{1/3}+V^{3/2}/\sqrt Y)\)。\(Y'\) 使用同一论证。[Erdős–Turán 不等式，式 (9)](https://doi.org/10.1016/j.aim.2021.107776) · [van der Corput 二阶导数估计](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf#page=5)

当 \(AB\le X^{0.02}\) 时，\(V\ge X^{0.48-o(1)}\)，而 \(Y,Y'\ll X\)。两次应用均满足下限。又

\[
 V^{3/2}Y^{-1/2}
 \ll X^{1/4+o(1)}\frac{\sqrt B}{A}
 \le X^{0.26+o(1)} .
\]

将 \(\sum_{V<i\le2V}1/i=\log2+O(1/V)\) 代回，所求有序对数统一为

\[
 \frac{H\log2}{AB}
 +O\left(X^{1/3}+\frac{H}{BU}\right).
\]

其中 \(H/(BU)\ll(\log X)^{O(1)}\)。若原始乘积窗口含左端点，为上界可将窗口左端稍向左扩，长度仍与 \(H\) 同阶。

## 联合矩的分层截断

固定 \(0<r<1\)，写 \(\alpha=1-r\)。每个素数使用两个标签，分别对应其是否整除 \(d\) 和 \(e\)。取固定正偶数 \(K\) 及固定 \(\eta>0\) 使 \(4K\eta\le0.01\)。令 \(z_0=X^\eta\)，把不超过 \(z_0\) 的素数按

\[
 z_0^{2^{-j-1}}<p\le z_0^{2^{-j}},\qquad j=0,1,2,\ldots
\]

分组，超过最后一个非空组的部分可略。每组素数倒数和有共同的绝对上界，来自 Mertens 估计在 \((w^{1/2},w]\) 的差，小 \(w\) 可直接估计。

在第 \(j\) 组，准确的权等于所有标签因子 \((1-\alpha{\bf1}_{p\mid d})\) 或 \((1-\alpha{\bf1}_{p\mid e})\) 之积。展开后取到偶数阶 \(k_j=K(j+1)\)。Bonferroni 不等式保证截断值在每对 \((d,e)\) 处都大于等于准确权，故各组截断值非负，可以逐组相乘。将 \(>z_0\) 的素数因子权略去也只会增大原始联合权 \(r^{\omega(d)+\omega(e)}\)。

为估计展开式主项，将两个标签的整除密度各替换成 \(1/p\)。即便同一素数的两个标签同时入选，格点公式也给 \(1/p^2\)。因而每组准确主值为

\[
 P_j=\prod_{p\ {\rm in\ group}\ j}(1-\alpha/p)^2 .
\]

由该组素数倒数和有界、\(\alpha<1\)，有 \(P_j\gg_r1\)。截断主值 \(B_j\) 与 \(P_j\) 的差在 0 与下一阶基本对称和之间。这一处 Bonferroni 可用独立 Bernoulli 变量解释，每个标签的概率取 \(\alpha/p\)。以常数 \(C_r\) 控制每组的两份标签概率总和，则

\[
 1\le B_j/P_j
 \le 1+O_r\left(\frac{C_r^{k_j+1}}{(k_j+1)!}\right).
\]

相对误差的上界可对 \(j\) 求和，故各组连乘最多带来一个固定乘数。全部准确主值的积与 \((\log z_0)^{-2(1-r)}\) 同阶，而固定 \(\eta\) 给 \(\log z_0=\eta\log X\)。

每个展开项唯一确定一对平方自由数 \(A,B\)，其绝对系数至多 1。反过来，由 \(A,B\) 的素因子及各素数唯一所在的组可以恢复全部标签选择，无重复系数。支撑满足

\[
 AB\le z_0^{\sum_{j\ge0}2^{-j}K(j+1)}
       = z_0^{4K}\le X^{0.01}.
\]

故项数至多 \(\sum_{n\le X^{0.01}}\tau(n)\ll X^{0.01}\log X\)。将格点公式逐项代入，带符号的主项准确合为 \(H\log2\prod_j B_j\)。所有格点误差取绝对值后总计 \(\ll X^{1/3+0.01+o(1)}\)，小于本题所需的 \(H\) 乘任意固定负对数幂。得到统一的联合矩上界

\[
 \sum_{\substack{U<d\le2U\\ de\in J}} r^{\omega(d)+\omega(e)}
 \ll_r H(\log X)^{-2(1-r)} .
\]

送审时的单层版本也可用 \(z_0=X^{10^{-4}/\log\log X}\)，在所有标签上截到 \(20\log\log X+O(1)\) 的偶数阶。遗漏主项至多 \((2\alpha\sum_{p\le z_0}1/p)^{k+1}/(k+1)!\)。支撑为 \(AB\le X^{0.002+o(1)}\)。其主值带 \((\log\log X)^{2(1-r)}\) 因子，分层版在固定幂的素数界上保留了该部分的节省。

## 不同乘积和切线

记 \(\Lambda=\log\log X,\ r=1/(2\log2),\ z=2r=1/\log2\)，并令 \(I(w)=1-w+w\log w\)。可核算 \(2I(r)=I(z)=\delta_F\)。记 \(\nu(n)=\sum_p\min(v_p(n),2)\)，则 \(\nu(de)\ge\omega(d)+\omega(e)\)，涵盖了两因子有公因子的情形。

对分界 \(z\Lambda\)，若 \(\omega(d)+\omega(e)\le z\Lambda\)，把联合矩乘 \(r^{-z\Lambda}\) 即可控制低尾有序对数，产生 \((\log X)^{-2I(r)}\)。对于其余 \(n\)，有 \(\nu(n)>z\Lambda\)。用 Shiu 对非负乘法函数 \(z^{\nu(n)}\) 的估计，再乘 \(z^{-z\Lambda}\)，得到 \(H(\log X)^{-I(z)}\)。高尾对整个乘积窗口仅计一次。低尾覆盖两个候选因子的尺度区间，至多需要 \(O(1+\log T)\) 个二倍区间。由此不同乘积总数至多 \(O(H(\log X)^{-\delta_F}(1+\log T))\)。[Shiu 无同余限制的短区间估计](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1)

对 \(m(a)\le2a+T\sqrt a\) 的假设，逐条切线强制在同一个窗口中出现 \(\gg H/T^2\) 个不同乘积。这里 \(X\asymp a,\ H\asymp T\sqrt a\)，切线重数至多 \(T^2+1\)，因子范围是 \([\sqrt a/T,4T\sqrt a]\)。这些条件恰在以上整除计数的统一范围内。上下界比较，给出送审的

\[
 \frac{m(a)-2a}{\sqrt a}\gg
      (\log a)^{\delta_F/2}(\log\log a)^{-1/2}.
\]

还可以在同一证明中，将两类的分界取为

\[
 W=z\Lambda-\frac{\log\Lambda}{\log2}.
\]

低尾矩乘 \(r^{-W}\) 多出 \(\Lambda^{\log r/\log2}\)，高尾矩乘 \(z^{-W}\) 多出 \(\Lambda^{\log z/\log2}\)。由于 \(T\ll(\log X)^{1/4}\)，低尾的区间个数为 \(O(\Lambda)\)。恒等式 \(1+\log r/\log2=\log z/\log2\) 使两项的上界一致，均为

\[
 O\bigl(H(\log X)^{-\delta_F}\Lambda^{\log z/\log2}\bigr).
\]

因此假设 \(m(a)\le2a+T\sqrt a\) 必然推出 \(T^2\gg(\log a)^{\delta_F}(\log\log a)^{-\log z/\log2}\)，而隐常数独立于 \(T\)。取 \(T=c(\log a)^{\delta_F/2}(\log\log a)^{-\gamma}\)，其中 \(c>0\) 为充分小的固定常数，即得开头所列的加强。这一选择对全部充分大的 \(a\) 都处在所需的 \(T\) 范围。
