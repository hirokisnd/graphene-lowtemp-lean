# Opening a gap in graphene with equipment that exists / 今ある装置でギャップを広げる方法

`routes.csv` compares twelve routes from different fields with their reported numbers and sources. The two calculations below ask which width and edge quality a route must reach. Compiled on 2026-12-25; the literature search was not exhaustive, and most sources were read through extracted summaries, so check a number at its source before relying on it.

## What the calculations say / 計算で分かったこと

Model: nearest-neighbour hopping 2.7 eV, edge bonds 12 % stronger, coherent transport, 300 K, strips 20 nm long. Electron–electron interaction is left out, and it usually widens ribbon gaps, so the absolute values are likely pessimistic. Use them to compare routes.

**1. Cutting is limited by edge roughness, not only by width** (`rough_strips.py`, `sweep.py`; 16 random strips per row).

| Mean width | Edge roughness (rms) | Median on/off | Median on-conductance, 2e²/h |
|---|---|---|---|
| 3 nm | 0 | 1×10⁴ | 1.5 |
| 3 nm | 0.15 nm (about one bond length) | 1×10² | 0.08 |
| 3 nm | 0.6 nm | 5×10¹ | 0.002 |
| 2 nm | 0 | 2×10⁶ | 0.8 |
| 2 nm | 0.3 nm | 7×10² | 0.001 |

So routes in which the crystal forms its own edges are preferable to routes that cut. 切るより、結晶が自分で縁を作る方法が有利です。

**2. In an array, one width class in three spoils the result** (`ribbon_arrays.py`). Smooth armchair ribbons fall into three classes by the number `N` of atom rows. The class `N = 3p + 2` has a gap of only about 0.1 eV at 2 nm. Growth that controls the width to 0.1 nm still produces all three classes.

| Mean width ± spread | All ribbons together, on/off | Without the class `3p + 2` |
|---|---|---|
| 3.5 ± 0.4 nm | 1×10¹ | 3×10² |
| 2.0 ± 0.2 nm | 2×10¹ | 5×10³ |
| 1.5 ± 0.2 nm | 2×10¹ | 3×10⁴ |

## Proposal (untested) / 提案(未検証)

Combine two known processes:

1. Grow ribbons on Ge(001) from molecular seeds and stop early. [Published growth](https://pmc.ncbi.nlm.nih.gov/articles/PMC9151757/) gives 2.1 nm after 6 minutes at 920 °C in a tube furnace, widening by 2.6 nm per hour.
2. Transfer the ribbons and make contacts and a gate, as in the same paper.
3. Remove the small-gap third by the method used for metallic carbon nanotubes: hold the wide-gap ribbons off with the gate and raise the drain voltage until the conducting ones burn. For [nanotube arrays](https://pubs.rsc.org/en/content/articlehtml/2014/nr/c4nr01690d) this raised on/off from about 2 to about 10⁴. We found no report of it for graphene ribbons, but the search was brief.

What could fail: the small-gap ribbons are not metals and the gate may not separate the classes clearly; heat may damage neighbours; transfer residue and contacts may dominate in ribbons this narrow. **Cheapest first test:** burn individual 2 nm ribbons, or a sparse array, and compare on/off before and after.
