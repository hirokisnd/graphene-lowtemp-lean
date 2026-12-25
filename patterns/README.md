# Hole patterns that open a gap in graphene / 穴あけでギャップが開くパターンの表

`patterns.csv` lists every periodic way to remove atoms from graphene with at most 24 atoms in the repeat unit of the intact sheet, under the conditions below: 2,048 patterns, of which 369 have a gap.
もとの原子数が24個以下の繰り返し単位について、下の条件を満たす原子の抜き方をすべて並べた表です。2,048通りのうち369通りでギャップが開きます。

**This is a simple model, not a prediction for a real sample.** Electrons hop only between nearest neighbours with equal strength `t`; removed atoms leave the others in place; edges are assumed passivated; there are no interactions and no disorder. Real gaps will differ. 簡単な模型の結果で、実物のギャップを予言するものではありません。

**Few of these patterns can have hydrogen edges.** Only 10 of the 369 gapped patterns leave room for hydrogen. Nine patterns were recomputed with density-functional theory in [`dft/`](dft/): gaps survive with hydrogen edges, but the simple model fails with nitrogen edges. 縁を水素でふさぐ余地があるのは10通りだけです。

## Conditions

- Equally many atoms are removed from the two sublattices. (Otherwise the model always has states at zero energy.)
- Every remaining atom keeps at least two bonds, and the sheet stays connected in two directions.
- Patterns related by translation, rotation or reflection are listed once, under their smallest period.

## Columns

| Column | Meaning |
|---|---|
| `a`, `b`, `d` | Repeat vectors `(a,0)` and `(b,d)` in the lattice basis `A1 = (3/2, √3/2)`, `A2 = (3/2, -√3/2)` (bond length 1) |
| `mask` | With `m = a*d`: bit `x + a*y` is 1 if atom A of cell `(x,y)` stays, bit `m + x + a*y` the same for atom B. Atom B of cell `(x,y)` is at `x*A1 + y*A2` and atom A at that point plus `(1,0)` |
| `cell_sites`, `removed` | Atoms in the intact repeat unit, and how many are removed |
| `status` | `gapped`; `gapless` (below 0.004 t); `undecided` (neither shown by `generate.py`) |
| `gap_over_t` | Gap found by minimisation |
| `gap_lower_bound_over_t` | Lower bound from the fact that energies change by at most 3 per unit of momentum. Floating point, rounding not controlled |
| `gap_eV`, `*_over_m0` | Conversion with `t = 2.7 eV`, bond length 1.42 Å |
| `worst_mass`, `best_mass` | Heaviest and lightest direction at the band edge, units `ħ²/(t a²)`, from finite differences |

## How it was checked

`verify.py` shares no code with `generate.py`. It finds bonds from atom positions, recomputes all 2,048 gaps from the full Hamiltonian, repeats the enumeration without symmetry reduction up to 14 atoms, and tests every gapped row against the proved bound on the mass. No disagreements on 2026-12-25. It also finds a zero-energy state (below 10⁻⁶ t) or a zero with non-zero winding number in all `gapless` rows and in the four `undecided` ones, so these four appear to be gapless too. These checks are numerical, not proofs.

```
python3 generate.py      # about a minute on 4 cores; needs numpy >= 2 and scipy
python3 verify.py 7      # about a minute on 4 cores
```
