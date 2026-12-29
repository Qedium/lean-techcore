# lean-techcore

简体中文 | [English](README.md)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445877.svg)](https://doi.org/10.5281/zenodo.25445877)

面向 **Lean 4.36.0** 的**零 Mathlib、纯 `Init`、零自定义公理**本科数学与战术基础库：体积精简到可直接打包进浏览器 **`wasm32`** 运行时，同时在桌面端 Lean 4 完全通用。

## 核心特性与实测指标

| 指标 | 实测值 |
| --- | --- |
| Lean 工具链 | `leanprover/lean4:v4.36.0` |
| 外部依赖 | 无（仅依赖 Lean 4 内置 `Init`，零 Mathlib） |
| 核心模块 | `TechCore/Analysis/Nonstandard.lean`（重导出入口）、`TechCore/Analysis/Nonstandard/Rationals.lean`、`TechCore/Analysis/Nonstandard/Reals.lean`、`TechCore/Analysis/Nonstandard/Ultrafilter.lean`、`TechCore/Analysis/Nonstandard/Hyperreal.lean`、`TechCore/Analysis/Nonstandard/Hypernat.lean`、`TechCore/Analysis/Nonstandard/Calculus.lean`、`TechCore/Audit.lean`、`TechCore/SpecCheck.lean` |
| 编译产物 `.olean` 体积 | 约 5.64 MiB（适配 `wasm32` 浏览器端） |
| 公理审计（51 条核心定理） | 严格仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零自定义 `axiom` |
| 独立内核重放 | 通过 `lean4export` + Rust `nanoda` 校验（`.github/workflows/independent-kernel.yml`） |

## 已涵盖模块（v0.1.0）

- **数系与非标准基础（`Q → R → 超滤子 → *ℝ → 标准部分 st`）**：有理数 `Q`、完备实数 `R`（阿基米德性质、上确界、单调有界收敛、闭区间套）、Zorn 引理构造非主超滤子 `U`、超实数域 `*ℝ`、无穷小 `ε` 与标准部分映射 `st`（`st_add`、`st_mul`、`st_inv`、`st_div`）。
- **7 个零依赖手动战术（Tactics）**：直接基于 `Init` 编写的轻量代数与不等式战术，无需引入 Mathlib 的重型战术依赖。
- **本科微积分与非标准分析核心定理**：
  - 数列极限（唯一性、加乘运算，以及与经典 `ε-N` 极限等价定理 `nsaSeqLim_iff_seqLim`）；
  - 连续性、介值定理（`nsa_ivt`）、极值定理（`nsa_evt`、`nsa_evt_min`）与闭区间一致连续性（`nsa_uniform_cont_of_cont`）；
  - 完整求导法则（常数、恒等、加、数乘、乘、幂、除、链式法则 `comp`）、Fermat 极值定理、Rolle 定理（`nsa_rolle`）、拉格朗日中值定理（`nsa_mvt`）与单调性判定（`deriv_pos_mono`）；
  - 超有限 Riemann 积分（线性性、常数积分）与微积分基本定理（`nsa_ftc`）。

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

- 补齐与非标准表述对应的经典 Weierstrass `ε-δ` 桥接定理模块。
- 逐步扩展本科数学基础模块（线性代数、初等概率论）。
- 接入 `Qedium/lean4-wasm` 打包为 `wasm32` 扩展包，支持在 `Qedium/lean-init-ide` 浏览器内按需加载。

## 开源许可

采用 [Apache-2.0](LICENSE) 与 [MulanPSL-2.0](LICENSE-MULAN) 双许可证。
