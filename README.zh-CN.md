# Graffiti WOWII 第 255、256 题的 Lean 4 证书：11 点和 14 点最小反例、总支配数最优系数 1

[English](README.md) · 简体中文

第 255、256 题的最小反例分别有 **11** 和 **14** 个顶点。两题的最大普适系数均为 **1**，第 256 题在连通二分图类中也达到该最优系数。上述主张均有 Lean 4 证书。 [原题目录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

## 题面与证明思路

对于有限连通简单图，令 $`\gamma_t`$ 为总支配数，$`M`$ 为相邻两点开邻域并集的最大基数。原猜想为 $`\gamma_tM\ge2|X|`$。

| 题目 | $`X`$ 的定义 | 最小反例的 $`(\lvert X\rvert,M,\gamma_t)`$ |
| --- | --- | --- |
| 255 | 图中心，即偏心率最小的顶点集合 | $`(11,7,3)`$ |
| 256 | 最小度顶点的开邻域之并 | $`(14,9,3)`$ |

第 255 题用度数约束和总支配集的邻域覆盖排除十阶及以下的反例。第 256 题利用小总支配集内部的邻接结构，证明十三阶及以下的图成立。显式小图达到这两个阶数。 [255 最小性](WOWII255Minimum.lean) · [256 最小性](WOWII256Minimum.lean)

总支配集的开邻域覆盖全图，而每个开邻域大小至多为 $`M`$，因此 $`\gamma_tM\ge |V|\ge |X|`$。第 255 题用有序对关联图，第 256 题用带公共顶点的分批二分图，使 $`\gamma_tM/|X|`$ 趋近于 $`1`$。 [255 最优系数](WOWII255Sharp.lean) · [256 最优系数](WOWII256Sharp.lean)

## 归属与复现

Derek Blair 已公开同构的 11 点反例，第 255 题也已有公开的无限反例族。第 256 题的官网注释记载了 Tony Newton 的 14 点反例和最小性证明，一般连通图上系数 1 已有公开论文。联合预印本于 2026 年 11 月 27 日从当前发布版本撤出。 [Blair 的反例](https://github.com/derekblair/math-proofs/blob/af6904cc3fa537b5c4dcea9561b24b69177c6ee1/research/lean-verified-2026-11-25/graffiti-255/PROOF255.md) · [在先反例族](https://github.com/f8bsd9yqgp-maker/Solved-conjectures-/blob/9a49179c1217e4e260e24b9d5d506432d1b328eb/proofs/graffiti-pc-255/README.md) · [官网注释](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) · [系数证明](https://github.com/srikant07-dev/graffiti-pc-conjecture-256/blob/314f74a234703f3860327586054c9fa9e08e45e7/paper.pdf)

Lean 证书覆盖两题反例、最小阶、最优系数与第 256 题连通二分图版本。 [复验脚本](Verify.ps1) · [复现命令](README.md#lean-4-verification)
