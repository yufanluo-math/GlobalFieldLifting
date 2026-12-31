# 从主定理追到算术输入

[稿件中的定义和定理](evidence/manuscript.json) 来自 `GlobalFieldLifting-Revised.tex` 第 90–102 和 111–116 行。下文限定 $K$ 为整体函数域，$\ell=\operatorname{char}K\ne p$。所引文件中的声明均可沿主定理的实际依赖关系查找。

## 1. 先检查证明的对象

[Claim.lean](Claim.lean) 只导入 Mathlib。`LiftingClaim.functionFieldLifting` 是一个封闭命题。展开后，给定 $K$ 为某个有限域 $F$ 上的 $F(t)$ 的有限扩张，给定有限域 $k$、素数 $p=\operatorname{char} k$、秩 $n$ 和连续表示 $\bar\rho:G_K\to\mathrm{GL}_n(k)$。在 $k$ 上取离散拓扑。无须 $F$ 是满常数域，无须 $K/F(t)$ 可分。

| 稿件中的要求 | 直接核对的 Lean 内容 |
|---|---|
| $G_K$ | `Field.absoluteGaloisGroup K`，即代数闭包的自同构群，取 Krull 拓扑。 |
| $E/E_0$ 有限，$E_0=W(k)[1/p]$ | $E_0$ 取 `FractionRing (WittVector p k)`，显式要求反演 $p$ 的局部化性质、$E$ 的特征零和相应的有限维数条件。 |
| $\mathcal O_E$ | 取 $\mathbf Z_p$ 在 $E$ 中的整闭包，要求其为完备离散赋值环且为有限 $\mathbf Z_p$ 模。拓扑固定为$\mathfrak m_E$ 进拓扑。 |
| 系数相容 | $j:W(k)\hookrightarrow\mathcal O_E$ 与域嵌入相容，$\bar j$ 由 $i:k\hookrightarrow k_E$ 给出。 |
| 矩阵提升 | $\rho$ 是连续群同态。对每个 $g$ 和每一矩阵元验证约化，并给出 $k_E\otimes_k k^n\simeq k_E^n$ 的显式等变同构。 |
| 有限分歧 | 存在一个非空有限集 $S$。对每个 $v\notin S$、每个 $w\mid v$ 和每个 $g\in I_w$，均有 $\rho(g)=1$。素点是 $K$ 的非平凡赋值环。 |

[ProveClaim.lean](ProveClaim.lean) 用证明过的主定理给出这个命题的证明。检查脚本先在无项目模块的环境中编译 `Claim.lean`，最后才把重放后的证明导入。这使主定理的表述可以先于证明单独检查。

## 2. 原来缺少的两步

[ProgressionCurve](src/GlobalProof/ProgressionCurve.lean#L91) 写成一个一般归约。参数 `cheb` 要求存在带指定 Frobenius 同余的素点，`du` 要求关于实际完备化的上同调结论。[CurveMain](src/Unconditional/CurveMain.lean#L38) 将它们分别取为 `Count.rosen913A F` 和 `duality_at_completions F hne`。从主定理向下的第一层依赖正好是以下四项。

| 出现位置 | 声明 | 作用 |
|---|---|---|
| 类型 | [Conclusion](src/GlobalProof/Conclusion.lean#L51) | 写出完整的提升结论 |
| 证明项 | [curve_1_1_progression](src/GlobalProof/ProgressionCurve.lean#L91) | 由两个算术结果和连续性构造提升 |
| 证明项 | [Count.rosen913A](src/Unconditional/FrobRosen.lean#L48) | 提供 Frobenius 同余 |
| 证明项 | [duality_at_completions](src/Unconditional/CurveMain.lean#L25) | 提供 Euler 公式、对偶和比较映射 |

旧的中间命题保留了可复用的参数。逐项检查这些参数由何处给出，才能判断主定理是否还需外部输入。例如 [Temporary.Literature](src/NewProof/TemporaryLiterature.lean#L42) 有两个字段，分别涉及标量的局部性质和紧支集对偶。[small_literature](src/GlobalProof/Iteration.lean#L54) 用 `ar.scalar` 和 `ar.compact` 构造这两个字段。这个结构由证明内部给出。

## 3. 如何得到两个算术结果

**指定 Frobenius。** 先在正规扩张上考虑常数域作用允许的次数。对周期恰当的参数值，[FrobOrbit](src/Unconditional/FrobOrbit.lean) 给出几何点的轨道计数。[FrobUpper](src/Unconditional/FrobUpper.lean) 用有界极点空间控制满足一个给定 Frobenius 同余的点数。假如指定元素始终不出现，其余元素的点数上界相加，将严格小于轨道给出的下界。见 [Count.count](src/Unconditional/FrobCount.lean#L30)。最后将这些点变为范数任意大的素点，再用有限集的范数有界得到无穷性。这里不固定素点次数，不要求扩张保持常数域。

**局部化与全局 Euler 公式。** 先由 [Tsen 定理及范数满射](src/Unconditional/TsenNorm.lean) 在几何子群上消去所需的标量二余循环，见 [geoSplit](src/Unconditional/TsenGeoSplit.lean#L35)。这给出[全局不变量之和为零](src/Unconditional/Reciprocity.lean#L15)。[常数域扩张的范数判据](src/Unconditional/BrauerHasseProof.lean#L24) 用于估计标量情形下二次局部化映射的核。对作用平凡的 $\mathbf F_p$，在含有 $\mu_p$ 的情形，所用的估计为
\[
 \#\ker(\operatorname{loc}^2)\,p^{\#S}\leq \#H^1.
\]
见 [GlobalScalar](src/Unconditional/GlobalScalar.lean#L53)。另一方面，[slowTower](src/Unconditional/EulerCurve.lean#L80) 控制常数域扩张中一余循环数目的增长，给出另一方向的 Euler 不等式。结合 [Shapiro 引理和向一般有限模的过渡](src/Unconditional/ShapiroScalar.lean) 得到 [euler_curve](src/Unconditional/CurveEuler.lean#L20)，即 $\#H^1=\#H^0\#H^2$。这个论证在紧支集完美对偶之前完成。

**紧支集配对。** 写 $T$ 为有限 $G_{K,S}$ 模，$B$ 为扭曲对偶。先在使作用平凡的开子群上用[置换模估计](src/Unconditional/ExtensionPermutation.lean#L55)，再[对诱导模归纳](src/Unconditional/DescentInduction.lean#L42)并[下降](src/Unconditional/DescentDiagonal.lean#L43)。得到
\[
  \#\operatorname{im}(\operatorname{loc}^2_T)\,\#H^0(G_{K,S},B)
       = \prod_{v\in S}\# H^2(K_v,T).
\]
给定 $H^1(G_{K,S},B)$ 中的非零类，用代表元 $y$ 在 $T\oplus\mathbf Z/p^j(1)$ 上定义
\[
  g(x,b)=\bigl(gx,\chi(g)b+\langle gx,y(g)\rangle\bigr).
\]
对[这个扩张模](src/Unconditional/TwistExtension.lean) 应用上述局部化判据，[得到检测非零类的局部数据](src/Unconditional/DescentTest.lean#L34)，进而[构造与之配对非零的紧支类](src/Unconditional/TwistDetect.lean#L41)。由此得到[右侧单射](src/Unconditional/DescentRight.lean#L36)。交换 $T,B$ 并比较阶数，[得到完美性](src/Unconditional/EulerPerfect.lean)。最后得到 [compact_duality](src/Unconditional/DescentRight.lean#L65)。局部不变量的归一化及上游代码的确切使用见[文献核对表](LITERATURE.md)。

## 4. 从有限层到特征零

对 $n\le 1$ 用[低秩论证](src/GlobalProof/Conclusion.lean#L169)。对 $n\ge 2$，见 [Propositions.lean](Propositions.lean)。

1. `proposition_9_4_curve` 选定系数扩张、分圆层和一个有限阶行列式提升，构造命题 10.1 所需的足够高的有限层逼近。
2. `proposition_10_1_curve` 在同一系数域上保留上述行列式，产出一个有限集 $S$ 和 $G_{K,S}$ 上的连续整表示。第二个命题中的逼近条件由第一步给出。这里的行列式由第一步选择。
3. 将表示拉回 $G_K$，用 [support_all](src/GlobalProof/Reductions.lean#L27) 检查所有延拓，用 [SpectralLift.conclusion](src/GlobalProof/Conclusion.lean#L82) 比较整数环和剩余表示。[curve_1_1_compatible](src/Unconditional/CurveMain.lean#L44) 进一步在同一商群上给出每一级约化及全部过渡相容性。

## 5. 怎样查一条依赖

在工程根目录运行以下命令即可查看从主定理出发的路径。输出附源文件名。输入部分名称可搜索声明或模块名。

~~~sh
python3 trace_proof.py GlobalProof.FF.small_literature
python3 trace_proof.py GlobalProof.FF.Descent.compact_duality
python3 trace_proof.py GroundTheory.ProfCoh.bijective_localDualityPairing
~~~

`type` 表示出现在声明类型中，`term` 表示出现在值、证明或其他构造信息中。路径只展示项目声明，Lean 和 Mathlib 的基础库常量另由内核和 `#print axioms` 处理。兼容约化和另一种主定理表述是主定理的推论，故不会从主定理反向搜到这两个推论。完整执行 `verify.py` 后，可用 `lake env python3 trace_proof.py --recompute` 比对本地依赖关系。
