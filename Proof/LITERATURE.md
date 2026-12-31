# 公开 Lean 成果与本工程的对应

核对对象是整体函数域 $K$，剩余表示的特征为 $p$，$\operatorname{char} K=\ell\ne p$。按证明中实际需要的结论列出对应关系。以下链接固定到源码版本，文献提供数学对照。主定理的参数中没有文献命题。

| 数学结果 | 公开 Lean 源码 | 本工程如何使用 |
|---|---|---|
| 局部 Tate 对偶 | [局部对偶的两侧同构](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/ProfiniteCohomology/LocalTateDuality/TensorHomDualRepRootsOfUnityIsoCartierPairing.lean#L130-L155) | 原文件直接编译。用 $(1,1)$ 和 $(2,0)$ 次配对。 |
| 局部 Euler–Poincaré 公式 | [局部上同调阶数公式](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/EulerCharGaloisOfCardEq.lean#L92-L101) | 原文件直接编译。在这里右端的商环只有一个元素。 |
| 局部 Brauer 不变量 | [可分闭包上的不变量同构](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolSep.lean#L11-L26) | 原文件直接编译。另证余链模型的比较以及算术 Frobenius 归一化。 |
| 曲线上的除子与空间维数 | [除子及有界极点空间](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/FunctionField/Divisor.lean) | 调整导入路径。使用 [Riemann 不等式](src/Unconditional/CGExistsBoundDegSubFinrankL.lean#L161) 等结果。 |
| Tsen 定理、范数满射 | [齐次形式](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/AlgebraicCurves/Cohomology/RiemannRoch/Tsen.lean#L53-L60) · [范数](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/AlgebraicCurves/FunctionFields/Tsen/NormSurjectiveOfTsen.lean#L31-L37) | 将证明移植到当前的函数域定义及 Lean 4.33.1，随后证明几何子群上的分裂。 |
| Chebotarev 的存在性推论 | [核对的密度定理](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L89-L115) 要求数域 | 在本工程证明函数域所需的无穷性，未声称形式化完整的密度公式。 |
| 紧支集对偶 | [具体全局定理](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/ProfiniteCohomology/PoitouTate/PoitouTateNineTermGs.lean#L15-L40) · [较早的条件性推导](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/GroundTheory/ProfiniteCohomology/PoitouTate/Deduction.lean#L15-L36) | 这两个陈述使用数域。函数域中由本工程证明所需的紧支配对、局部化像及其相容性。 |
| 全局 Euler–Poincaré 公式 | [Milne，I，定理 5.1 及注 5.2(a)](https://jmilne.org/math/Books/ADTnot.pdf#page=75) | 在本工程证明被 $p$ 的某个幂杀掉的有限模的公式，包含 $p=2$。 |

这里的检索结论限于核对过的版本。未找到可以直接应用的全局函数域版本，无法据此断言其他仓库中不存在这样的证明。

## 1. 局部结果的适用范围

取任一素点 $v$。$K_v$ 是非阿基米德局部域。局部 Galois 群取可分闭包的自同构群。上游的有限离散模为 `Rep (ULift ℤ)`，要求模的阶在 $K_v$ 中非零。若有限模 $T$ 被 $p^j$ 杀掉，$|T|$ 是 $p$ 的幂，因而在 $K_v$ 的整数环中为单位。这里也包括 $T=0$。没有选择“在 $p$ 上方”的函数域素点。

* 上游 Tate 配对要求 $r+s=2$。用 [EulerTateTransfer](src/Unconditional/EulerTateTransfer.lean#L47) 在 $(1,1)$ 次取转置映射的单射性，用 [BrauerTatePerfect](src/Unconditional/BrauerTatePerfect.lean#L28) 在 $(2,0)$ 次取两个方向的双射性。借助一套相容的 $p$ 幂次单位根，把有限扭曲对偶模与 Cartier 对偶比较。见 [EulerTate](src/Unconditional/EulerTate.lean)。
* 上游 Euler 公式的右边为 $|\mathcal O_v/(|T|)|^{-1}$。由上述单位条件，[EulerComparison](src/Unconditional/EulerComparison.lean#L31) 得到 $|H^1|=|H^0||H^2|$。这是局部公式。
* [BrauerEmbedding](src/Unconditional/BrauerEmbedding.lean#L77) 和 [BrauerRepresentatives](src/Unconditional/BrauerRepresentatives.lean#L58) 处理上游同构与本工程乘法余循环的比较。[BrauerRule](src/Unconditional/BrauerRule.lean) 计算非分歧循环商上的不变量，固定符号。仅有抽象群同构不足以规定该符号。

## 2. 从曲线理论到函数域的全局输入

**Tsen 定理。** 公开陈述取代数闭常数域 $C$、超越元 $x$、$C(x)$ 的有限可分扩张 $L$，以及次数 $0<d<n$ 的 $n$ 元齐次多项式，得到非平凡零点。范数定理用于有限扩张 $E/L$。上游还给出[重新选取分离超越元的版本](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/AlgebraicCurves/FunctionFields/Tsen/NormSurjectiveOfTsen.lean#L81-L91)。本工程用自己的有界极点空间建立 [Tsen.form](src/Unconditional/TsenForm.lean) 与 [Tsen.norm](src/Unconditional/TsenNorm.lean)，最后在 [Tsen.geoSplit](src/Unconditional/TsenGeoSplit.lean#L35) 中应用。不需为原来的 $K/F(t)$ 添加可分性假设。上游 [ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314) 也有[有限阿贝尔扩张的整体函数域互反律](https://github.com/n-yamaguchi-0729/ClassFieldTheory/blob/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll/ClassFieldTheory/Theorems/FunctionField/FiniteReciprocity.lean#L75)。该命题针对 idèle 类群的范数商，不直接给出一般有限 Galois 扩张中指定共轭类的无穷性，或有限模的紧支集对偶。

**Frobenius。** [Rosen，*Number Theory in Function Fields*，定理 9.13A](https://link.springer.com/book/10.1007/978-1-4757-6046-0) 对整体函数域的有限 Galois 扩张及共轭类给出正的 Dirichlet 密度。参见[标明原定理编号的陈述](https://www.impan.pl/shop/en/publication/transaction/download/product/82671#page=2)。旧接口 [Rosen913A](src/GlobalProof/CheboRestrict.lean#L25) 只保留无穷多个素点满足的算术 Frobenius 同余。对指定的 $\sigma$，在 $v$ 上选 $w$ 及 $\sigma$ 的一个共轭 $\tau$，要求 $\tau(x)-x^{\#\kappa(v)}\in\mathfrak m_w$ 对所有 $x\in\mathcal O_w$ 成立。[Count.rosen913A](src/Unconditional/FrobRosen.lean#L48) 在 Lean 中给出这个结论。允许常数域扩大，没有指定 $v$ 的次数。数域 Chebotarev 文件经公共模块间接导入，未用来证明这个函数域命题。

**全局 Euler 公式。** 公开仓库的 [globalEulerChar_full](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/WeilBound/CoreStatements/PublishedTheorems/GlobalEulerCharacteristic/GlobalEulerCharOfLemmaX.lean#L9-L14) 证明了 [GlobalEulerChar](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/ReciprocityTheory/Hypotheses/GalCoh.lean#L226-L231)。打开定义可以看到显式的 `[NumberField F]`，不能用来处理正特征底域。对非空有限素点集 $S$ 及 $G_{K,S}$ 的有限离散 $p$ 幂挠模 $T$，$|T|$ 在所有素点都是单位，且无阿基米德素点。Milne 的公式化为 $|H^1|=|H^0||H^2|$。[EulerIdentity](src/Unconditional/Reduction.lean#L20) 同时要求 $H^1$ 有限。[euler_curve](src/Unconditional/CurveEuler.lean) 给出该陈述的证明，对模的作用无半单性要求。

**紧支集对偶。** 已核对的上游 `poitouTate_duality_gs` 使用 $\overline{\mathbf Q}$ 的有限数域子域、包含整除 $N$ 的有限素点集、非零 $N$、被 $N$ 杀掉的有限离散模，以及 $N$ 为奇数或底域全虚的条件。其 `Deduction` 文件还要求开子群上的对偶前提。函数域的底域条件已经不同。[Lim，定理 4.2.6](https://arxiv.org/pdf/1104.1484#page=32) 给出全局域上的对偶正合三角形。取 $\mathbf Z_p$ 系数以及集中于零次的有限模，对照所需的 $H_c^2$ 与 $H^1$ 配对。Lean 的实际目标 [GlobalCup](src/Unconditional/EulerInputs.lean#L33) 还指定素点延拓、共轭、迹和系数配对。见 [Descent.compact_duality](src/Unconditional/DescentRight.lean#L65) 与 [duality_at_completions](src/Unconditional/CurveMain.lean#L25)。这里没有将 Lim 的一般导出范畴定理作为公理，也没有声称已形式化该定理的所有一般性。

## 3. 怎样核对来源

[来源清单](evidence/sources.json) 记录十二份逐一取回比对的上游文件及 SHA-256。[归档核对记录](evidence/upstream.json) 列出固定版本、原文件地址、原件与移植件的校验值。以 `manifest.json` 中的 `mode = upstream` 为准，710 个模块与上游归档逐字节一致。另记录八个曲线理论文件和五个 Tsen 相关文件的移植关系。保留了 Yamaguchi 仓库中相应的 [LICENSE](LICENSE) 及 [NOTICE](NOTICE)，两者对应所移植的外部来源。

可选的独立复核命令如下。第一条需要网络，后两条可合并使用。核对源码来源与核对证明分开运行。

~~~sh
python3 audit_upstream.py --online
python3 audit_upstream.py --rh /path/to/riemann-hypothesis-40e56bab026552e089d7afcfeff08d2defb9c005.tar.gz
python3 audit_upstream.py --cft /path/to/ClassFieldTheory-dd6dad148c10d51f94b4d1972d89a4fcaff89314.tar.gz
~~~
