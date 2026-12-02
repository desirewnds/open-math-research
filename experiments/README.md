# 两色和积实验

第四轮从原始因子对生成有限图，核对最短奇环、条数、同积分支距离以及最少同色因子对。原图方法在 13 个阈值处有数据，另外独立核对越过阈值后的端点和一条避开旧中点的显式 31 环。相邻参数的实验穷举了首个被删见证以及平衡因子的分类，并以精确有理数比较平台密度下界。[原图 BFS 与运行命令](critical-cycles.md) · [全窗口复算日志](critical-window-verification.log) · [平台程序](parameter_plateaux.py) · [平台输出](parameter-plateaux.log)

第三轮用整数矩形枚举同时求无穷分支首点 $m(a)$ 与每点都有上边的起点 $F(a)$。参数 $a=10^{10}$ 的精确端点另有从首点一直走到显式无穷路径的四因子流证书。[推导、数据和复现命令](upward-thresholds.md) · [逐边证书日志](explicit-tail-path.log)

环境为 Windows x64。图搜索及证书检查使用 Python 3.13.7 标准库，计算都是整数运算，没有随机选择。最后一条比较出版版的命令需要含 pypdf 的解释器，本机复核时使用 Python 3.12.14 与 pypdf 6.21.4。下列命令从本项目根目录运行。

```powershell
python experiments/sum_product.py --certificates experiments/certificates.json --extra-certificates 32 53 54 106 --tail-through 160 --extra 200 300 500 | Set-Content -Encoding ascii experiments/component-values.csv
python experiments/verify_certificates.py experiments/certificates.json
python experiments/compare_source_table.py PATH_TO_PUBLISHER_PDF
```

第一步取 2013 年表 3 中 $1\le a\le31$ 的端点作候选，对每个候选的前一整数和自身分别搜索原始和积图。成功时保存覆盖 $[1,N-1]$ 的位串和一条 $[1,N]$ 内的奇环。四个额外参数的候选端点先由同积分支公式产生，再在原图上独立搜证。恢复覆盖范围、余数处理及两图的关系见手稿。[生成程序](sum_product.py) · [证书](certificates.json) · [公式计算表](component-values.csv)

第二步不调用搜索程序。逐对核对每份染色，再对奇环逐边从和与积的判别式反求两个整数因子，检查严格不等式和最小因子门槛。下界附带的位串以顶点 1 为第 0 位，小端位序，压缩为 zlib + Base64。在 $a=1$ 的边上，和与积的大小可能颠倒，检查器会尝试两种端点顺序。有限结论的正确性可独立于一般公式复核。[证书检查器](verify_certificates.py)

第三步从出版方 PDF 的第 4 页（刊页 84）提取 105 对参数和阈值，与本次数据逐项比较。两次从同一出版地址下载得到不同的 PDF 文件指纹，105 对印刷数值的内容哈希一致。脚本报告输入文件指纹、核验表头和全部数值的规范化哈希，再逐行比较。两处差异的直接证书均包含在 JSON 中。另一个独立的审查得到长度 31 的替代奇环及很小的下界证书。[逐格比对程序](compare_source_table.py) · [审查者的短证书](../reviews/component-threshold.md)

## 实际核验输出

```text
PASS: 35 exact thresholds; 4526104 admissible factor pairs below cutoffs
PASS: 35 odd-cycle witnesses at cutoffs; all a=1..31 present

a,printed_threshold,computed_threshold
53,210675,219102
54,215784,224532
Compared 105 rows: 103 agree, 2 differ.
```

本批主程序的奇环长度依次为 $31,33,35,47$（$a=32,53,54,106$）。对 $a=106$ 原图单独证得 $S(106)=1\,595\,512$。对 $a=200,300,500$ 的数值分别为 $10\,120\,000,32\,220\,000,147\,250\,000$，这三个额外点使用已证明覆盖的同积分支算法，本批没有为它们另外生成完整原图的证书。

SHA-256 校验值分别为 63050e90076b92163a3616526171140ca459c5a919f948181fd402b41aeb9a53（JSON）和 004f916b4b9978db82410041f2ef90fc50fa29f990b795b96b3a051493df689b（CSV）。文件换行约定随平台而变，跨平台复核以解码后的证书测试结果为准。

## 第二轮的空切口

新实验取 $W=\lfloor8\sqrt a\rfloor$，在 $s\le2a+W$ 内按同积矩形参数列出所有向上的边。对每个起点只保留最大跳长即可完整确定哪些切口有边跨过。小参数的独立对照直接按原始因子对的积进行分组，比较全部起点的最大跳长。[扫描及小规模对照](layer_cuts.py) · [完整 14 行结果](layer-cuts.csv)

第二个程序单独复核每个报告的空切口与对应阈值下界。若一条边的起点为 $s$、跳长为 $j$，则 $4aj\le(s-2a)^2$。给定 $j$ 后枚举所有可能跨越切口的起点，再枚举 $j(2s+j)$ 的每一种整数分解，按两对因子差的平方差恢复因子并核对正数、奇偶和严格不等条件。它不调用扫描程序。下列命令从项目根目录运行，只用 Python 3 标准库。

```powershell
python experiments/layer_cuts.py --check
python experiments/layer_cuts.py --scale 8 32 53 54 100 200 500 1000 10000 100000 1000000 10000000 100000000 1000000000 10000000000 | Set-Content -Encoding ascii experiments/layer-cuts.csv
python experiments/verify_layer_cuts.py experiments/layer-cuts.csv
```

```text
PASS: 388 windows, all maximal jumps agree
PASS: 14 empty cuts and endpoint lower bounds; 247 candidate pairs of sums
```

$a=10^{10}$ 时，扫描至偏移 $800000$，其中 $312604$ 个切口没有跨边，最后一个的偏移是 $690802$，故 $S(a)-a^3\ge690802a^2$。作为对照，$a=53,54$ 的最后空切口给出的下界恰为出版表中两项偏小的值。没有跨边是阈值下界的充分条件。由此不能推断一个参数的精确阈值或极限增速。[平方差复核](verify_layer_cuts.py) · [数学证明](../papers/second-order-lower-bound.tex)
