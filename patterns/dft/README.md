# Density-functional check of nine hole patterns / 9個のパターンの第一原理計算

The table in [`patterns.csv`](../patterns.csv) comes from a simple model with frozen atoms. Here nine patterns are recomputed with density-functional theory (PBE), letting atoms and the in-plane cell relax.

## Findings / 分かったこと

1. **Most patterns leave no room for hydrogen at the hole edge.** With ideal positions, only 10 of the 369 gapped patterns keep edge hydrogens more than 1.4 Å apart; in the others two hydrogens would point into the same missing atom (0.6 Å). `python3 geometry.py` lists the 10. Only one of them, `6 2 2 1898951`, is among the 11 patterns that look best in the simple model (gap 0.3–2 eV, worst mass ≤ 0.26). ギャップが開く369通りのうち、縁を水素でふさぐ余地があるのは10通りだけです。
2. **With hydrogen edges the gap survives** in all five patterns tried, 0.87–1.86 eV in PBE. The two C18H6 patterns stay within 0.1 eV of the simple model; the other three open 0.2–0.4 eV wider. 水素でふさいだ5個は、すべてギャップが残りました。
3. **With nitrogen edges the simple model fails.** Three of the four sheets buckle by 0.8–1 Å, two of them contain N–N bonds, and gaps shrink to 0.13–0.83 eV. In the flat one (N4) the valence band edge is a nitrogen lone pair, which the model does not contain. 窒素でふさぐと、簡単な模型は当てはまりません。
4. `H2` (C18H6, a hexagonal array of six-atom holes) has a gap of 1.8 eV and nearly the same mass, 0.34–0.37, for electrons and holes in every direction. `H1` has light holes (0.16–0.21), but its electrons are heavy in one direction because a second conduction band lies within 0.1 eV of the first.

## Results

Gaps in eV, masses in electron masses (lightest – heaviest direction). All numbers and the relaxed structures: `results.csv`, `relaxed.extxyz`.

| Name | Pattern `a b d mask` | Formula | Model gap | PBE gap | Hole mass | Electron mass | Out-of-plane, Å |
|---|---|---|---|---|---|---|---|
| H1 | 6 2 2 1898951 | C14H8 | 0.94 | 1.14 | 0.16–0.21 | 0.17–about 1 | 0.0 |
| H2 | 6 2 2 4062159 | C18H6 | 1.88 | 1.79 | 0.35–0.37 | 0.34–0.36 | 0.0 |
| H3 | 3 1 3 48975 | C12H6 | 0.71 | 1.11 | 0.16–0.81 | 0.14–1.0 | 0.2 |
| H4 | 3 1 4 2488911 | C14H8 | 0.62 | 0.87 | 0.15–0.69 | 0.14–0.74 | 1.5 |
| H5 | 3 1 4 3144319 | C18H6 | 1.91 | 1.86 | 0.19–1.3 | 0.17–2.0 | 0.0 |
| N1 | 11 2 1 916703 | C8N8 | 1.15 | 0.40 | 0.7–1.6 | 0.2–4.6 | 0.8 |
| N2 | 6 2 2 4193247 | C14N6 | 1.07 | 0.83 | 4–8 | 0.25–0.27 | 1.0 |
| N3 | 4 2 3 4192767 | C14N6 | 0.82 | 0.52 | 0.8–2.2 | 0.22–0.40 | 0.8 |
| N4 | 3 0 4 8386559 | C18N4 | 0.40 | 0.13 | 0.6–1.2 | 0.11–0.31 | 0.0 |

Gaps: plane waves at 500 eV for H1–H5, atomic-orbital basis (dzp) for N1–N4. The two agree within 0.1 eV for H1–H5. Masses: dzp basis, finite differences; in `results.csv` the worst electron mass of H1 (1.7) is distorted by the nearby second band.

## Limits / 限界

- **PBE usually underestimates gaps.** Treat the values as estimates, probably too low, and use them to compare patterns.
- Relaxation started from slightly displaced atoms in one repeat unit. Vibrational stability, larger reconstructions, and how to make such sheets were not examined.
- No magnetism was found in H1, H3, H4 and N4 when starting from antiferromagnetic order; the others were not tested.
- Hydrogen-edged hole arrays in graphene have been studied with density-functional theory before, for example [arXiv:0904.1396](https://arxiv.org/abs/0904.1396) and [arXiv:1812.06249](https://arxiv.org/abs/1812.06249). We did not check whether these nine sheets, H2 in particular, are already in the literature.

## Method

GPAW 26.11 with its PBE datasets, ASE 3.30. Pre-relaxation with GFN1-xTB (tblite). Relaxation with plane waves at 400 eV to forces below 0.04 eV/Å, 11 Å cell height. At this cutoff the stress of nitrogen-containing cells is far from converged, so `pulay.py` measures `(2/3) E_cut dE/dE_cut` and `relax.py` adds it to the stress. Check: for H1 and N4 the energy minimum against cell size, recomputed at 550 eV, lies within 0.05 % of the relaxed cell (`cell_check.py`).

Order of the scripts, run in one directory with a line of `jobs.txt` as arguments: `prerelax.py`, `pulay.py NAME`, `relax.py`, `bands.py NAME`, `edge_check.py NAME pw`, `orbital_check.py NAME`, `spin_check.py NAME`. Start the GPAW scripts with `gpaw python`. About four hours on 4 cores in total.
