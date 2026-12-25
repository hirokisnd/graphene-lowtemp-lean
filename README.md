# graphene-lowtemp-lean

グラフェンの低温での電子比熱とスピン磁化率の法則を、[Lean 4](https://lean-lang.org) で機械検証した定理集です。
Machine-checked low-temperature laws for the electronic specific heat and spin susceptibility of graphene and strained honeycomb lattices.

A machine-readable index of all theorems, conventions and limits is in [`theorems.json`](theorems.json).

## Results / 証明したこと

Nearest-neighbour tight-binding electrons on the honeycomb lattice, no interactions, half filling except in the section on doping. The three hoppings `t₁, t₂, t₃ > 0` may differ, as in strained graphene. `C(T)` is the electronic specific heat per unit cell (two atoms, both spins), with `k_B = 1`. In the last two rows `t₃` names the strongest bond.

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

## Spin susceptibility and a ratio that ignores strain / 磁化率と、ひずみによらない比

`χ(T)` is the zero-field spin susceptibility per unit cell, in units where the electron's magnetic moment is 1.

| Phase / 状態 | `χ` as `T → 0` | `C / (T χ)` as `T → 0` | Theorems |
|---|---|---|---|
| Semimetal / 半金属 | `χ / T → 2 log 2 / (π S)` | `→ 9 ζ(3) / (2 log 2)` ≈ 7.80 | `spinSusceptibility_semimetal`, `ratio_semimetal` |
| Merging point / 境目 | `χ / √T →` positive constant | `→` another constant ≈ 5.38 | `spinSusceptibility_merging`, `ratio_merging` |
| Gapped / ギャップあり | | `≥ (Δ/T)²` at every `T`, so it diverges | `ratio_gapped` |

In the first two rows the limit of the ratio is the same for every choice of hoppings. 上の2つの状態では、比の極限は飛び移りの強さによりません。The decimal values are numerical, not proved.

## Doped graphene / 電子を足し引きした場合

At a fixed chemical potential `μ` with `0 < μ < min(t₁ + t₂ - t₃, t₃ - |t₁ - t₂|)` the specific heat is linear in temperature (`dopedSpecificHeat_linear`):

`C / T → (μ / 6) ∫_{-π}^{π} dθ / A(μ, θ)`,

where `A(μ, θ)` is the area of the triangle with sides `t₁`, `t₂` and `|t₃ - μ e^{iθ}|`. The formula is exact in `μ`, not an expansion in weak doping. For unstrained graphene it covers `0 < μ < t`, up to the van Hove energy. For weak doping the coefficient behaves as `π μ / (3 S)` (`doping_coefficient_small`). Negative `μ` gives the same values (`dopedSpecificHeat_neg`).

比熱は温度に比例し、係数は三角形の面積の逆数を角度で積分した式になります。弱いドープに限った近似ではありません。

This rests on an exact change of variables for the lattice (`integral_cell_eq_valueSet`): the Bloch element `w = t₁ e^{ik₁} + t₂ e^{ik₂} + t₃` has density `1 / (area of the triangle with sides t₁, t₂, |w - t₃|)`. The density of states of the honeycomb lattice has long been known in terms of elliptic integrals; this is another form of it. The linear law itself is Sommerfeld's.

## From a finite crystal / 有限の結晶から

The definitions above average over a continuum of momenta. That is justified here: the `N × N` crystal with periodic boundary conditions is written as a matrix on its `2N²` atoms, its exact spectrum is computed (`crystalHamiltonian_charpoly`), and its specific heat per cell converges to `specificHeat` as `N → ∞` (`crystalSpecificHeat_tendsto`).

有限の大きさの結晶のハミルトニアンから出発して、その比熱が `specificHeat` に収束することも証明しています。

To treat another thermal quantity, use the general theorems `semimetal_average` and `merging_average`.

## Patterned graphene: a wide gap costs light carriers / 穴あきグラフェン: ギャップを広げると電子は重くなる

Cutting a periodic pattern of holes can turn graphene into a semiconductor. For **every** periodic pattern, whatever its shape and size, a band edge at energy `E₀ > 0` with effective mass `m` in some direction satisfies (`Pattern.inverse_mass_le`)

`1 / m ≤ 4 t² / E₀ + (3/2) t`, that is `1 / m ≤ 8 t² / E_g + (3/2) t` with the gap `E_g = 2 E₀`

(units: `ħ = 1`, bond length 1). With `t = 2.7 eV` and a gap of 1 eV this means `m ≥ 0.06` electron masses. The theorem also allows on-site energies and weakened bonds. It comes from a bound that holds at any distance from the band edge (`Pattern.edge_growth`). `holeyPattern` shows that every way of removing atoms from a sheet with an `N₁ × N₂` repeat unit is covered (every periodic pattern has one), and `Pattern.act_flip` that levels come in pairs `±E` when there are no on-site energies.

どんな形・大きさの穴を周期的にあけても成り立つ限界式です。ギャップを広げるほど、電子は必ず重くなります。

That second-order perturbation theory ties light masses to small gaps is textbook physics, and gap–mass relations have been studied for particular meshes (for example [doi:10.1063/1.4807426](https://doi.org/10.1063/1.4807426), of which we read only the title). What is added is an explicit constant, valid for all patterns at once, with a machine-checked proof. The constant is not claimed to be the best possible: in the list below `E_g / m` reaches 5.1 `t²`.

[`patterns/`](patterns/) has a machine-readable list of all 2,048 patterns with up to 24 atoms per intact repeat unit, with their gaps and masses. That list is numerical, not proved. 24原子以下の全パターンの表も置いています。こちらは数値計算です。 Nine of them were rechecked with density-functional theory in [`patterns/dft/`](patterns/dft/); only 10 of the 369 gapped patterns leave room for hydrogen at the hole edges.

Experimental routes to a gap, with equipment and reported numbers, are compared in [`routes/`](routes/). 実験でギャップを作る方法の比較は `routes/` にあります。

## What is new and what is not / 新しい点と既知の点

The `T²` and `T^{3/2}` laws are known physics. [arXiv:2306.14128](https://arxiv.org/abs/2306.14128) gives both coefficients, for equal hoppings and for `(t, t, 2t)`, by replacing the lattice with a continuum model near the Dirac points, and checks them numerically. The values proved here agree with its equations (10) and (11). This repository proves them for the lattice model itself, with no continuum approximation, and for arbitrary positive hoppings.

The susceptibility and the ratio follow from the same densities of states, so physicists would expect these results. What is added is the proof.

We did not find an earlier rigorous or machine-checked proof, or the triangle-area form of the coefficient, in a web and GitHub code search on 2026-12-24. That search was not exhaustive. If you know one, please open an issue.

`T²` と `T^{3/2}` の法則そのものは物理では既知です。ここで新たに行ったのは、近似に置き換えず格子模型のまま、任意の正の飛び移りの強さについて証明し、機械で検証したことです。先行する証明や三角形の面積による表し方は、2026年12月24日の検索では見つかりませんでしたが、網羅的な調査ではありません。

## Not covered / 扱っていないこと

- Electron–electron interactions, disorder, next-nearest-neighbour hopping.
- Doping at or above the first van Hove energy, and the specific heat at fixed electron number rather than fixed chemical potential.
- The lattice-vibration (phonon) specific heat, which dominates in real graphene over most temperatures. 実際のグラフェンの比熱の大部分は格子振動によるもので、ここでは扱っていません。
- Orbital magnetism. Only the response of the electron spin is treated.
- Explicit error bounds at finite temperature for the power laws, or at finite `N` for the crystal.
- How the hoppings depend on a given strain.
- For hole patterns: relaxation of the atoms around a hole, edge chemistry, and hoppings stronger than `t`.

## What a human needs to check / 人が確かめる箇所

Lean checks the proofs. Only the definitions in [`GrapheneLowTemp/Defs.lean`](GrapheneLowTemp/Defs.lean), the definitions in [`Susceptibility.lean`](GrapheneLowTemp/Susceptibility.lean), [`Density.lean`](GrapheneLowTemp/Density.lean), [`Doped.lean`](GrapheneLowTemp/Doped.lean), [`GapMass.lean`](GrapheneLowTemp/GapMass.lean) and [`Crystal.lean`](GrapheneLowTemp/Crystal.lean), and the statements of the theorems in the tables need reading. 証明の正しさは Lean が判定するので、読む必要があるのは定義と定理の文だけです。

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
