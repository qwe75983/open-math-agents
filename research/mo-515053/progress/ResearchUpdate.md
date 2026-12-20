# 四个非零整数的五次幂之和为 1 · 研究记录

2026 年 12 月 13 日。原题只有 $a^5+b^5+c^5+d^5=1$。本文中“平衡分支”另要求 $S=a+b+c+d=1$。没有找到反例，没有完成原题，也未判断首创性。

## 结果和可信度

| 结果 | 核验方式 |
|---|---|
| 任意 $S$ 的雅可比符号限制，含 $S=-29,31$ 的具体排除 | Lean，GlobalJacobi.lean |
| 平衡分支两个大间距对应的整数均须有特定因数分解 | Lean，DoubleSplit.lean |
| 平衡分支的佩尔起点范围、CRT 枚举范围、由证书推出下界的推理 | Lean，CertificateBridge.lean |
| 平衡分支任意一对和不能是 $-u$ 或 $u+1$，$1\le u\le3$，以及排除 0、1 | 先前的 Lean 证明 BalancedProgress.lean |
| 同类排除扩展到 $4\le u\le100$，底数无上界 | 数学论证及 Python 有限证书，见 PellCertificates.md |
| 平衡分支若有解，最大绝对值须至少为 160,096,021,602,160,082 | Lean 条件定理加 Python 精确有限检查，见下文 |

计算部分没有接入 Lean 内核。conditional_height 和 finite_height 的参数 hc 是必须核实的数学假设，公理检查不代表已核实它。完全由 Lean 验证的平衡分支数值下界仍为 7300。

## 一、不限制线性和

固定一种配对，取 $u=a+b,\ v=c+d,\ X=a^2+b^2,\ Y=c^2+d^2$。恒等式

$$4(a^5+b^5)=5uX^2-u^5$$

给出整数 $N=(u^5+v^5+4)/5=uX^2+vY^2$。对正因子 $m\mid |N|$，若 $m$ 与 $N/m$ 互质，则雅可比符号 $J(-uv,m)$ 不可能等于 $-1$。由于 $S$ 为奇数，$N$ 也为奇数。

反设等于 $-1$。存在素数 $p\mid m$ 使 $J(-uv,p)=-1$。利用 $(uX)^2-(-uv)Y^2=uN$ 以及交换两项后的恒等式，必有 $p\mid X,Y$。所以 $p^2\mid N$，从而 $p^2\mid m$。同时约掉 $p^2$，原符号不变，分母严格变小，矛盾。如果 $p\equiv3\pmod4$，则 $p\mid X$ 本身就迫使 $p\mid a,b$，与 $J(-uv,p)=-1$ 冲突。因此这种素数连偶数次幂也不能例外。

实例为 $S=-29$ 时不能有一对和为 8，$S=31$ 时不能为 $-5$。对应分解分别为 $|N|=409\cdot33893$ 和 $N=157\cdot77023$。前一个素因子分别给出矛盾。另有两条整族限制，$S\equiv6\pmod7$ 时一对和不能模 7 余 3，$S\equiv31\pmod{47}$ 时一对和不能模 47 余 43。

global_filter.py 对 $S=-29,31,-59,61$ 各检查 1000 对异号配对和，取与 $S$ 反号的那一项绝对值从 1 至 1000。互质筛选后再用符号限制，依次剩 198、280、239、147 对。剩余只表示没有被该判据排除。

## 二、平衡分支的两个必要分解

绝对值排序 $A>B\ge C\ge D>0$ 后，标准符号为 $(-A,B,C,-D)$。设 $u=A-B,\ v=A-C,\ w=A+D,\ p=2u+1$，且

$$K(j)=[j(j+1)]^2+j(j+1)+1.$$

则 $K(v)$ 可分为两个大于 1 且小于 $5p^2v^3$ 的因子，$K(w)$ 可分为两个大于 1 且小于 $w^3$ 的因子。由于 $K(w)>w^4$，后一组两个因子还都大于 $w$。两者都不能为素数。

对和分别为 $-j,j+1$ 的两对，令 $X,Y$ 为各对的平方和，$R=|X-Y|,\ F=(j+1)Y-jX,\ U=j(j+1)$。有

$$F^2-UR^2=K(j),\qquad [F-(U+1)R][F+(U+1)R]=K(j)(1-R^2).$$

当 $R\ge2$，两个方括号均非零，绝对值均小于 $(j+2)^2(R+1)$。将 $K(j)$ 作为左侧乘积的因子拆到两项上。为控制大小，令 $q=2v+1,\ n=2w+1$。两种配对各有 $2R_v=pn-q,\ 2R_w=n-pq$。利用已证的 $pq<A,\ n<4pq,\ 10p^2<q$，得到 $R_v,R_w\ge2$ 且 $R_v\le2p^2q,\ 8R_w\le6w+3$。代入即得两条上界。详见 DoubleSplit.sizes。

double_benchmark.csv 沿用前期 $u=1,\ldots,50$、$5p^2\le v<15p^2$ 样本。先前剩 9719 对，去掉间距 1 至 3 剩 9242 对，再仅用 $K(v)$ 排除 1048 对，余 8194 对。该数据未使用后续间距 4 至 100 的证书，不可当作猜想完成比例。

## 三、独立的有限高度检验

设最大绝对值为 $H$。BalancedProgress.lean 中 CubicGap.original_bound 已证明 $H>(2u+1)^4$，此处 $u=A-B$ 为最小间距。若 $H\le (2L+3)^4$，只需检查 $u\le L$。间距 1 至 3 已完全排除。

给定 $u$，令 $v=u+1,\ D=uv,\ K=D^2+D+1$。从 PellCertificates.md 的佩尔起点 $(x,y)$ 取 $A_0=vy-ux,\ r=x-y$。CertificateBridge.crt_seed 证明

$$D<A_0,\quad A_0^2\le vK,\quad A_0^2\equiv1\pmod D,\quad r^2=(A_0^2-K)/D.$$

height_crt.py 对互素的 $u,v$ 分别枚举模平方根，再用中国剩余定理合并。奇素数幂模 1 的平方根为正负 1，模 $2^e$ 在 $e\ge3$ 时另有 $2^{e-1}\pm1$。对每个候选 $A_0$ 用整数平方根检验 $r^2$，保留两个符号，由 $x=A_0+vr,\ y=A_0+ur$ 还原全部正起点。沿正递推直到某一坐标超过 $2(2L+3)^8$。此后坐标严格递增，故不可能遗漏底数绝对值不超过 $(2L+3)^4$ 的解。每一步检查原题要求的两个完全平方条件。

取 $L=10000$，检查 23,602,740 个候选、21,588 个起点和 157,832 个佩尔点，无非零解。height_check.py 另行以 $y^2\equiv1\pmod u$ 枚举，在 $L=100,300$ 时与 CRT 版本分别同得 298、834 个起点及 2323、6473 个佩尔点。有限高度计算没有依赖间距 4 到 100 的雅可比符号证书。

## 四、如何复核

使用 Lean 4.33.1 与对应 Mathlib。在已配置 Mathlib 的工程里，把这几个文件放在同一目录，将生成的 BalancedProgress.olean 所在目录加入 LEAN_PATH。以下为 PowerShell 示例。

~~~powershell
lake env lean -DautoImplicit=false -o BalancedProgress.olean BalancedProgress.lean
$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"
lake env lean -DautoImplicit=false DoubleSplit.lean
lake env lean -DautoImplicit=false CertificateBridge.lean
lake env lean -DautoImplicit=false GlobalJacobi.lean
~~~

前四条 Python 命令只需标准库，后三条另需 SymPy。所有计算都可以离线进行。

~~~text
python verify_gaps.py
python full_product.py
python height_crt.py 10000
python height_check.py 300
python cross_check.py
python double_filter.py
python global_filter.py
~~~

## 五、仍缺的证明

目前没有对任意 $u$ 一致有效的符号覆盖定理。有限高度上界以外，平衡分支仍有 $u\ge101$ 的待解情形。非平衡分支的新条件只能排除部分配对。所有结论均为本地工作，未发布到外部平台。

