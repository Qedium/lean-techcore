# lean-techcore

简体中文 | [English](README.md)

面向 **Lean 4.36.0** 的**零 Mathlib、纯 `Init`、零自定义公理**本科数学与战术基础库：体积精简到可直接打包进浏览器 **`wasm32`** 运行时，同时在桌面端 Lean 4 完全通用。

## 核心特性与实测指标

| 指标 | 实测值 |
| --- | --- |
| Lean 工具链 | `leanprover/lean4:v4.36.0` |
| 外部依赖 | 无（仅依赖 Lean 4 内置 `Init`，零 Mathlib） |
| 核心模块 | 9 个 Lean 模块（见下方列表） |
| 编译产物 `.olean` 体积 | 约 5.64 MiB（适配 `wasm32` 浏览器端） |
| 公理审计（51 条核心定理） | 严格仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零自定义 `axiom` |
| 独立内核重放 | 通过 `lean4export` + Rust `nanoda` 校验（`.github/workflows/independent-kernel.yml`） |

<details>
<summary>9 Lean modules</summary>

- `TechCore/Analysis/Nonstandard.lean`（重导出入口）
- `TechCore/Analysis/Nonstandard/Rationals.lean`
- `TechCore/Analysis/Nonstandard/Reals.lean`
- `TechCore/Analysis/Nonstandard/Ultrafilter.lean`
- `TechCore/Analysis/Nonstandard/Hyperreal.lean`
- `TechCore/Analysis/Nonstandard/Hypernat.lean`
- `TechCore/Analysis/Nonstandard/Calculus.lean`
- `TechCore/Audit.lean`
- `TechCore/SpecCheck.lean`

</details>

## 已涵盖模块（v0.1.0）

- **数系与非标准基础（`Q → R → 超滤子 → *ℝ → 标准部分 st`）**：有理数 `Q`、完备实数 `R`（阿基米德性质、上确界、单调有界收敛、闭区间套）、Zorn 引理构造非主超滤子 `U`、超实数域 `*ℝ`、无穷小 `ε` 与标准部分映射 `st`（`st_add`、`st_mul`、`st_inv`、`st_div`）。
- **7 个零依赖手动战术（Tactics）**：直接基于 `Init` 编写的轻量代数与不等式战术，无需引入 Mathlib 的重型战术依赖：`finite_tac`、`inf_zero`、`inf_close`、`st_calc`、`nsa_ring`、`r_order`、`nsa_linarith_step`。
- **本科微积分与非标准分析核心定理**：
  - 数列极限（唯一性、加乘运算，以及与经典 `ε-N` 极限等价定理 `nsaSeqLim_iff_seqLim`）；
  - 连续性、介值定理（`nsa_ivt`）、极值定理（`nsa_evt`、`nsa_evt_min`）与闭区间一致连续性（`nsa_uniform_cont_of_cont`）；
  - 完整求导法则（常数、恒等、加、数乘、乘、幂、除、链式法则 `comp`）、Fermat 极值定理、Rolle 定理（`nsa_rolle`）、拉格朗日中值定理（`nsa_mvt`）与单调性判定（`deriv_pos_mono`）；
  - 超有限 Riemann 积分（线性性、常数积分）与微积分基本定理（`nsa_ftc`）。

## 使用示例

```lean
import TechCore

#check @PureNSA.Hyperreal.hasNSADerivAt_sq
#check @PureNSA.Hyperreal.nsa_ftc

#print axioms PureNSA.Hyperreal.hasNSADerivAt_sq
#print axioms PureNSA.Hyperreal.nsa_ftc
```

## 本地构建与审计

```bash
python3 scripts/verify_ssot.py
python3 -m unittest discover -s scripts
lake build
lake env lean TechCore/SpecCheck.lean
lake env lean TechCore/Audit.lean
```

## 路线图

- 补齐与非标准表述对应的经典 Weierstrass `ε-δ` 桥接定理模块。
- 逐步扩展本科数学基础模块（线性代数、初等概率论）。
- 接入 `Qedium/lean4-wasm` 打包为 `wasm32` 资源包，支持在 `Qedium/lean-init-ide` 浏览器内加载。

## 开源许可与引用

采用 [Apache-2.0](LICENSE) 或 [MulanPSL-2.0](LICENSE-MULAN) 双许可证（`(Apache-2.0 OR MulanPSL-2.0)`）。

Qedium 伞型项目归档记录见 Zenodo DOI [![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25445877-blue)](https://doi.org/10.5281/zenodo.25445877)（`10.5281/zenodo.25445877`）。
