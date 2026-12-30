# lean-techcore

简体中文 | [English](README.md)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445877.svg)](https://doi.org/10.5281/zenodo.25445877)

面向 **Lean 4.36.0** 的**零 Mathlib、纯 `Init`、零自定义公理**本科数学、非标准分析与轻量自动化战术基础库：体积精简到可直接打包进浏览器 **`wasm32`** 运行时，同时在桌面端 Lean 4 完全通用。

## 核心特性与实测指标

| 指标 | 实测值 |
| --- | --- |
| Lean 工具链 | `leanprover/lean4:v4.36.0` |
| 外部依赖 | 无（仅依赖 Lean 4 内置 `Init`，零 Mathlib） |
| 核心模块 | `TechCore/Analysis/Nonstandard.lean`（重导出入口）、`TechCore/Analysis/Nonstandard/Rationals.lean`、`TechCore/Analysis/Nonstandard/Reals.lean`、`TechCore/Analysis/Nonstandard/Ultrafilter.lean`、`TechCore/Analysis/Nonstandard/Hyperreal.lean`、`TechCore/Analysis/Nonstandard/Hypernat.lean`、`TechCore/Analysis/Nonstandard/Calculus.lean`、`TechCore/Analysis/Nonstandard/InternalTransfer.lean`、`TechCore/Analysis/Nonstandard/Topology.lean`、`TechCore/Analysis/Nonstandard/SContinuity.lean`、`TechCore/Analysis/Nonstandard/Loeb.lean`、`TechCore/Analysis/Nonstandard/Suite.lean`、`TechCore/Analysis/ClassicalBridge.lean`、`TechCore/Algebra/Basic.lean`、`TechCore/LinearAlgebra/Basic.lean`、`TechCore/NumberTheory/Basic.lean`、`TechCore/Topology/Metric.lean`、`TechCore/Probability/Finite.lean`、`TechCore/Undergrad.lean`、`TechCore/Tactic/Ring.lean`、`TechCore/Tactic/Linarith.lean`、`TechCore/Tactic/NormNum.lean`、`TechCore/Tactic/FieldSimp.lean`、`TechCore/Tactic.lean`、`TechCore/Audit.lean`、`TechCore/SpecCheck.lean` |
| 编译产物 `.olean` 体积 | 约 18.3 MiB（适配 `wasm32` 浏览器端） |
| 公理审计（83 条核心定理） | 严格仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零自定义 `axiom` |
| 独立内核重放 | 通过 `lean4export` + Rust `nanoda` 校验（`.github/workflows/independent-kernel.yml`） |

## 已涵盖模块（v0.2.0）

- **数系与非标准分析全家桶（`PureNSA`）**：
  - 有理数 `Q`、完备实数 `R`、Zorn 引理构造非主超滤子 `U`、超实数域 `*ℝ`、无穷小 `ε`、标准部分映射 `st` 与非标准微积分（数列极限、介值/极值定理、求导法则、Rolle/MVT、超有限 Riemann 积分与 FTC）；
  - **内部集、溢流与传递原理（`InternalTransfer.lean`）**：`*ℕ`/`*ℝ` 内部集、内部归纳法、溢流/下溢流原理、罗宾逊序列引理与基础传递原理；
  - **非标准拓扑学（`Topology.lean`）**：单子（Monad）、星系（Galaxy）、开闭集的非标准刻画、罗宾逊紧致性定理与单无穷下标 Bolzano-Weierstrass；
  - **S-连续性、超有限级数与 Loeb 预测度（`SContinuity.lean`、`Loeb.lean`）**：影函数连续性、非标准级数无穷尾巴 Cauchy 准则、一二阶泰勒展开，以及超有限计数测度与 Loeb 预测度。
- **零 Mathlib 轻量自动化战术套件（`TechCore/Tactic/`）**：
  - 反射式交换环归一化（`tc_ring`、`tc_ring_nf`）、自动清分母（`tc_field_simp`）、Fourier-Motzkin 线性不等式求解（`tc_linarith`）、内核校验数值化简（`tc_norm_num`）与正性证明（`tc_positivity`），覆盖 `Nat`、`Int`、`PureNSA.Q`、`PureNSA.R` 与 `*ℝ`，严格零 `native_decide`。
- **本科数学核心基础（`TechCore/Undergrad.lean`）**：
  - **经典 `ε-δ` 桥接（`ClassicalBridge.lean`）**：经典 Weierstrass 连续性/导数与非标准分析定义的双向等价桥接定理；
  - **抽象代数（`TechCore/Algebra/Basic.lean`）**：`TCMonoid`、`TCGroup`、`TCAbelianGroup`、`TCRing`、`TCCommRing`、`TCField`、同态与核及 `Int`/`PureNSA.Q`/`PureNSA.R` 实例；
  - **线性代数（`TechCore/LinearAlgebra/Basic.lean`）**：向量空间、线性映射、`Mat2`（行列式乘法性、伴随与可逆性）与 `Mat3`；
  - **初等数论（`TechCore/NumberTheory/Basic.lean`）**：整除、GCD、Bézout 恒等式、欧几里得引理、素数无穷定理与模同余算术；
  - **度量空间拓扑（`TechCore/Topology/Metric.lean`）**：度量空间、开闭集、`ε-δ` 与开集原像连续性等价、Cauchy 序列与 `PureNSA.R` 完备性；
  - **有限概率论（`TechCore/Probability/Finite.lean`）**：有限概率空间、补集与容斥公式、条件概率与 Bayes 公式、期望线性性与 Markov 不等式。

## 本地构建、SSOT 校验与公理审计

```bash
python3 scripts/verify_ssot.py
python3 -m unittest discover -s scripts
lake build
lake env lean TechCore/SpecCheck.lean
lake env lean TechCore/Audit.lean
```

结构化元数据由 `formalization.yaml` 统一维护，并由 `.github/workflows/ci.yml` 与 `AGENTS.md` 强制执行。文档与治理的对抗式评审挂载组织共用的 [Qedium Doc Tavern v5.0](https://github.com/Qedium/.github/blob/main/governance/doc-tavern/README.md) 指针与领域专家包（[Qedium tavern-experts.md](https://github.com/Qedium/.github/blob/main/.github/tavern-experts.md)，`D1`–`D6`），其中 **`D4` Lean 4 纯内核与数学陈述保真度审计**覆盖 `lean-techcore`；评审纪要统一归档至 [Doc Tavern 本地归档](https://github.com/Qedium/lean-init-ide/blob/main/docs/governance/doc-tavern/INDEX.md)（严禁再发往 Discussions）。

## 路线图

- 接入 `Qedium/lean4-wasm` 打包为 `wasm32` / `wasm64` 按需扩展包，支持在 `Qedium/lean-init-ide` 浏览器内按需加载。
- 后续扩展多元微积分、初等 ODE 与更深入的 Loeb 测度构造。

## 开源许可

采用 [Apache-2.0](LICENSE) 与 [MulanPSL-2.0](LICENSE-MULAN) 双许可证。
