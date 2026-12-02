# 二阶下界的独立审查

审查日期为 2026-12-02。审查者为独立上下文中的 Codex AI。本次按图的定义、逐条边的整数参数和 Shiu 的短区间估计重新推导，采用数学证明核验。人类同行评审尚待进行。

**结论。** 设 \(K\) 为所有充分大和值所属的同积分支，\(m=\min K\)。存在绝对正常数 \(c\)，使所有充分大的整数 \(a\) 都满足

\[
m-2a\ \ge c\sqrt a\,\frac{(\log a)^{\delta/2}}{\sqrt{\log\log a}},
\qquad \delta=1-\tfrac12\exp(1)\log 2>0 .
\]

由 \(S(a)=a^2(m-a-1)\)，减少绝对常数后可得 \(S(a)-a^3\gg a^{5/2}(\log a)^{\delta/2}/\sqrt{\log\log a}\)。特别地，\((S(a)-a^3)/a^{5/2}\to+\infty\)。该结论覆盖全部充分大参数。

## 单条跨边

同一个积的两组合法因子按由小到大排列。若两个和值为 \(s<s+j\)，记外侧一组为 \(b_0<b_3\)，内侧一组为 \(b_1<b_2\)。因子和 \(x+P/x\) 在 \(x<\sqrt P\) 上严格递减，所以 \(b_0<b_1<b_2<b_3\)。令 \(t=\gcd(b_0,b_1)\) 并写 \(b_0=pt,\ b_1=(p+u)t\)。其中 \(p,u,t\ge1\) 且 \(\gcd(p,p+u)=1\)。同积推出 \(b_2=ph,\ b_3=(p+u)h\)，由 \(b_2>b_1\) 得 \(h=t+v,\ v\ge1\)。于是

\[
 pt\ge a,\quad pv>tu,\quad s=2pt+pv+tu,\quad j=uv,\quad
 2s+j=(2p+u)(2t+v).
\]

故 \(j=(pv)(tu)/(pt)<(pv+tu)^2/(4pt)\)。这里的严格性来自原始因子 \(b_1<b_2\)，同时说明边的方向和步幅都是确定的。

## 所有切线都必须被跨越

令 \(R=\sqrt a,\ D=TR,\ 1\le T\le(\log a)^{1/4}\)，假设 \(m\le2a+D\)。有一条从 \(m\) 至某个 \(>2a+2D\) 的有限路径。对 \([2a+D,2a+2D]\) 中每个整数 \(\ell\)，取这条路径首次从 \(\le\ell\) 到 \(>\ell\) 的边，记两端为 \(s\le\ell<s+j\)。由 \(pv+tu\le s-2a\le2D\) 得 \(j<T^2\)。即使较大端点跨过最右切线，这个上界仍由较小端点单独控制。

令 \(n=2s+j\)。因为 \(0\le\ell-s<j\)，所以 \(|n-2\ell|\le j<T^2\)。所有这种 \(n\) 都落在

\[
 J=[4a+2D-T^2,\ 4a+4D+T^2] .
\]

\(J\) 的长度 \(H=2D+2T^2\asymp D\)，并且 \(J\) 中的数均与 \(a\) 同阶。切线个数至少为 \(\lfloor D\rfloor\)，每个 \(n\) 最多可对应 \(T^2+1\) 个不同的整数切线。因此需要 \(\gg D/T^2\) 个不同的 \(n\)。

在 \(n=(2p+u)(2t+v)\) 中，两因子各至多 \(2(pv+tu)\le4D\)。又 \(p,t\le2D,\ pt\ge a\)，故两因子各至少 \(a/D=R/T\)。以下估计计数 \(J\) 内所有有分解 \(n=de,\ R/T\le d,e\le4D\) 的不同整数。

## 短区间估计及其条件

令 \(\omega(n)\) 为不同素因子的个数，\(\nu(n)=\sum_p\min(v_p(n),2)\)。分解 \(n=de\) 允许两个因子相等或具有公因子。对每个素数都有 \(\min(v_p(de),2)\ge\boldsymbol1_{p\mid d}+\boldsymbol1_{p\mid e}\)，所以 \(\nu(de)\ge\omega(d)+\omega(e)\)。

Shiu 的短区间上界可用于固定的非负乘法函数 \(F\)，其条件包括 \(F(p^k)\le A^k\) 及对任意 \(\varepsilon>0\) 有 \(F(n)\ll_\varepsilon n^\varepsilon\)。取模数 1，固定 \(0<\beta<1/2\)。若 \(x^\beta<h\le x\) 且 \(F(p)=w\) 为常数，用素数倒数的 Mertens 估计可得

\[
 \sum_{x-h<n\le x}F(n)\ll_F h(\log x)^{w-1}.
\]

所用的无同余限制版本在 Nair–Tenenbaum 论文首页明确包括 \(q=1\)。Pollack 的定理 A 也写明 \(0\le b<q\) 及其常数依赖，可直接取 \(q=1,\ b=0\)。[Shiu 原文的书目与 DOI](https://doi.org/10.1515/crll.1980.313.161) · [Nair–Tenenbaum 的定理表述](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1) · [Pollack 定理 A](https://www.pollack-math.net/brunmultiplicative4.pdf#page=1)

取 \(r=\exp(1)/4<1,\ z=2r>1\)。对 \(F(n)=r^{\omega(n)}\) 有 \(F(n)\le1\)。对 \(F(n)=z^{\nu(n)}\) 有 \(F(p)=z,\ F(p^k)=z^2\ (k\ge2)\)，且 \(F(n)\le z^{2\omega(n)}\ll_\varepsilon n^\varepsilon\)。最后一个界来自将小于 \(z^{2/\varepsilon}\) 的有限多个素数分开处理。两函数满足全部增长条件。对 \(J\)，有 \(x\asymp a,\ h\asymp D\ge\sqrt a\)。对因子区间 \([Y,2Y]\)，可用长度 \(Y\) 的区间并单独计入端点。两类都可统一固定 \(\beta=1/3\)，所有隐常数可独立于 \(a,T\)。

## 两个尾部及配对数

记 \(L=\log\log a,\ I(w)=1-w+w\log w\)。因子区间用 \(O(1+\log T)\) 个 \([Y,2Y]\) 覆盖，所有 \(Y\) 都满足 \(\log Y\asymp\log a\)。低于阈值的因子数满足

\[
\#\{Y\le d\le2Y:\omega(d)\le rL\}
 \ \ll\ r^{-rL}Y(\log Y)^{r-1}
 \ \ll\ Y(\log a)^{-I(r)} .
\]

对每个这样的 \(d\)，区间 \(J\) 至多允许 \(1+H/Y\) 个整数伙伴。因为 \(Y\le4D,\ H\asymp D\)，每个二倍区间贡献 \(\ll D(\log a)^{-I(r)}\)。若两个因子中至少一个落在低尾，可以选它作 \(d\)，得到的上界允许同一整数被重复计数。

余下分解满足 \(\nu(n)>2rL=zL\)。在 \(J\) 上使用 \(z^{\nu(n)}\) 得

\[
 \#\{n\in J:\nu(n)>zL\}
 \ \ll\ z^{-zL}D(\log a)^{z-1}
 \ =\ D(\log a)^{-I(z)} .
\]

由 \(\log r=1-2\log2,\ \log z=1-\log2\) 可直接核算 \(I(r)=I(z)=1-\tfrac12\exp(1)\log2=\delta\)。严格凸函数 \(I\) 在 1 处唯一取零，因此 \(\delta>0\)。于是 \(J\) 中合格的不同整数至多 \(\ll D(1+\log T)(\log a)^{-\delta}\) 个。

## 反证中的常数

上下两次计数合起来说明，只要 \(m\le2a+D\)，就有某个固定 \(b>0\) 使

\[
 T^2(1+\log T)\ge b(\log a)^\delta .
\]

选 \(T=c(\log a)^{\delta/2}/\sqrt{\log\log a}\)。对每个固定 \(c>0\) 和充分大的 \(a\)，均有 \(1\le T\le(\log a)^{1/4}\)。左式除以 \((\log a)^\delta\) 后趋于 \(c^2\delta/2\)。选 \(c\) 使 \(c^2\delta/2<b\)，即可对全部充分大的 \(a\) 排除 \(m\le2a+D\)。整数切线的取整误差为常数，已计入上述重数界。

## Ford 估计与自然密度

令 \(\delta_F=1-(1+\log\log2)/\log2=0.086071\ldots\)。设 \(X\le a<2X,\ L_X=\log X,\ \lambda_X=\log\log X\)。固定 \(b\in\mathbb R,\ A>0\)，在整块取同一个 \(T=A L_X^{\delta_F/2}\lambda_X^b\)，并记 \(c_a=2a+\lfloor T\sqrt a\rfloor\)。对充分大的 \(X\)，有 \(1\le T=o(\sqrt X)\)。若 \(m(a)\le c_a\)，从 \(m(a)\) 到尾部的路径穿过 \(c_a\)。沿上文的边记号，\(pv+tu\le T\sqrt a\)，故有整数

\[
 n=2s+j,\qquad 4a\le n\le 10X,\qquad |n-2c_a|\le j<T^2/4 .
\]

\(n\) 的两个见证因子均至多 \(2T\sqrt a\)，故其中较小者 \(d\) 满足 \(\sqrt X/T<d\le\sqrt{10X}\)。在这一整块上，\(2c_a\) 随整数 \(a\) 每步至少增加 4，所以一个给定的 \(n\) 最多服务 \(O(1+T^2)\) 个 \(a\)。为每个例外 \(a\) 任选一个 \(n\) 就可使用这个重数界。

Ford 的二倍区间估计对 \(3\le y\le\sqrt Y\) 给出

\[
 H(Y,y,2y)\ll Y(\log y)^{-\delta_F}(\log\log y)^{-3/2},
\]

其中 \(H\) 计数不超过 \(Y\)、有因子位于 \((y,2y]\) 的整数，隐常数绝对。取 \(Y=20X\)，从 \(\sqrt{10X}\) 向下用半开二倍区间覆盖，最后一个左端严格低于 \(\sqrt X/T\)。每段均有 \(y\gg\sqrt X/T,\ 2y\le\sqrt{10X}\)，故 \(\log y\asymp L_X,\ \log\log y\asymp\lambda_X\)，并满足定理的端点条件。共 \(O(1+\log T)\) 段，与重数相乘后，例外占比为

\[
 \ll T^2(1+\log T)L_X^{-\delta_F}\lambda_X^{-3/2}
 \ll_{A,b}\lambda_X^{\,2b-1/2}.
\]

因此所提 \(b<1/4\) 的结论成立。[Ford，式 (1.1) 与常数约定](https://ford126.web.illinois.edu/wwwpapers/hxy2y.pdf#page=1)

同一计数还能直接用 Ford 定理 1(v) 的宽区间估计。取 \(Y=20X,\ y=\sqrt X/(2T),\ z=\sqrt{10X}\)。对充分大的 \(X\)，有 \(Y>100000,\ 100\le y\le z-1,\ y\le\sqrt Y,\ 2y\le z\le y^2\)。整段 \((y,z]\) 已包含见证因子。令 \(u=\log(z/y)/\log y\)。定理给出

\[
\frac{H(Y,y,z)}{Y}\ll u^{\delta_F}\bigl(\log(2/u)\bigr)^{-3/2}.
\]

此处 \(u\asymp(1+\log T)/L_X,\ \log(2/u)\asymp\lambda_X\)。因此整块的例外占比进一步降至

\[
 \ll T^2(1+\log T)^{\delta_F}L_X^{-\delta_F}\lambda_X^{-3/2}
 \ll_{A,b}\lambda_X^{\,2b+\delta_F-3/2}.
\]

这将 \(b\) 的范围扩至所有 \(b<3/4-\delta_F/2\)。推导的上端点严格，幂次为零时此估计仅给一个常数上界。[Ford，《Annals of Mathematics》168 (2008)，定理 1(v)，第 371 页](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=5)

具体地，写 \(\Phi_b(t)=(\log t)^{\delta_F/2}(\log\log t)^b\)。当 \(X\le a<2X\) 时，\(\Phi_b(a)/\Phi_b(X)\to1\) 对整块一致。要核验任一固定 \(B>0\)，在块上取 \(A=2B\)，则充分大块中 \(m(a)-2a\le B\sqrt a\,\Phi_b(a)\) 的整数均满足 \(m(a)\le c_a\)。对任意 \(\varepsilon>0\)，所有足够大的完整二倍块的例外比例都小于 \(\varepsilon\)。若 \(2^J\le N<2^{J+1}\)，计数至 \(N\) 时，将最后的部分块按完整块估计，再求前面几何级数的和，得到总例外数至多 \(O_\varepsilon(1)+2\varepsilon N\)。先令 \(N\to\infty\)，再令 \(\varepsilon\downarrow0\)，即得

\[
 \lim_{N\to\infty}\frac{1}{N}\#\{a\le N:m(a)-2a\le B\sqrt a\,\Phi_b(a)\}=0
 \quad(B>0,\ b<3/4-\delta_F/2).
\]

这正是该比值在自然密度意义下趋于正无穷。若要求给定 \(b\) 时在一个密度一的集合上取通常极限，可先取 \(b<b'<3/4-\delta_F/2\) 并应用 \(b'\) 的结论，因为 \(\Phi_{b'}(a)/\Phi_b(a)\to\infty\)。
