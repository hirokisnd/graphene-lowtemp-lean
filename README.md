# graphene-lowtemp-lean

グラフェンの低温での電子比熱の法則を、[Lean 4](https://lean-lang.org) で機械検証した定理集です。
Machine-checked low-temperature laws for the electronic specific heat of graphene and strained honeycomb lattices.

A machine-readable index of all theorems, conventions and limits is in [`theorems.json`](theorems.json).

## Results / 証明したこと

Nearest-neighbour tight-binding electrons on the honeycomb lattice, half filling, no interactions. The three hoppings `t₁, t₂, t₃ > 0` may differ, as in strained graphene. `C(T)` is the electronic specific heat per unit cell (two atoms, both spins), with `k_B = 1`. In the last two rows `t₃` names the strongest bond.

| Phase / 状態 | Condition / 条件 | Law as `T → 0` / 低温の法則 | Theorem |
|---|---|---|---|
| Semimetal / 半金属 | each hopping < sum of the other two | `C / T² → 9 ζ(3) / (π S)` | `specificHeat_semimetal` |
| Merging point / 境目 | `t₃ = t₁ + t₂` | `C / T^{3/2} →` explicit constant | `specificHeat_merging` |
| Gapped / ギャップあり | `t₃ > t₁ + t₂`, `Δ = t₃ - t₁ - t₂` | `T log C → -Δ`, and `C ≤ 4 (Δ/T)² e^{-Δ/T}` for `T ≤ Δ/2` | `specificHeat_gapped_log`, `specificHeat_gapped_le` |

**`S` is the area of the triangle whose three sides are the three hoppings.** `S` は、3つの飛び移りの強さを3辺とする三角形の面積です。

- Unstrained graphene: `C / T² → 12√3 ζ(3) / (π t²)` per cell (`specificHeat_graphene`).
- At a fixed mean square hopping, unstrained graphene has the smallest `T²` coefficient (`coefficient_minimal`). 飛び移りの強さの二乗平均が同じなら、ひずみのないグラフェンの係数が最小です。
- Relabelling the bonds does not change `C` (`specificHeat_swap₁₂`, `specificHeat_swap₁₃`), so the table covers every choice of positive hoppings.

The constant at the merging point is

`(1 - 2^{-3/2}) Γ(7/2) ζ(5/2) · √π Γ(1/4)/Γ(3/4) / (π² √(t₁ t₂ (t₁+t₂)/2))`.

## What is new and what is not / 新しい点と既知の点

The `T²` and `T^{3/2}` laws are known physics. [arXiv:2306.14128](https://arxiv.org/abs/2306.14128) gives both coefficients, for equal hoppings and for `(t, t, 2t)`, by replacing the lattice with a continuum model near the Dirac points, and checks them numerically. The values proved here agree with its equations (10) and (11). This repository proves them for the lattice model itself, with no continuum approximation, and for arbitrary positive hoppings.

We did not find an earlier rigorous or machine-checked proof, or the triangle-area form of the coefficient, in a web and GitHub code search on 2026-12-24. That search was not exhaustive. If you know one, please open an issue.

`T²` と `T^{3/2}` の法則そのものは物理では既知です。ここで新たに行ったのは、近似に置き換えず格子模型のまま、任意の正の飛び移りの強さについて証明し、機械で検証したことです。先行する証明や三角形の面積による表し方は、2026年12月24日の検索では見つかりませんでしたが、網羅的な調査ではありません。

## Not covered / 扱っていないこと

- Electron–electron interactions, disorder, doping, next-nearest-neighbour hopping.
- The lattice-vibration (phonon) specific heat, which dominates in real graphene over most temperatures. 実際のグラフェンの比熱の大部分は格子振動によるもので、ここでは扱っていません。
- The passage from a finite real-space lattice to the momentum average. The average is taken as the definition of the energy.
- An explicit error bound at finite temperature for the `T²` and `T^{3/2}` laws.
- How the hoppings depend on a given strain.

## What a human needs to check / 人が確かめる箇所

Lean checks the proofs. Only the definitions in [`GrapheneLowTemp/Defs.lean`](GrapheneLowTemp/Defs.lean) and the statements of the theorems in the table need reading. 証明の正しさは Lean が判定するので、読む必要があるのは定義と定理の文だけです。

## Build

```
lake exe cache get
lake build
lake env lean Audit.lean   # fails if anything beyond the three standard axioms is used
```

GitHub Actions runs the same checks on every push.

## How this was made

The statements, proofs and text were written by Claude (Anthropic) at the request of the repository owner. No physicist or mathematician has reviewed them.

License: Apache 2.0
