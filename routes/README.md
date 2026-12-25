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

**2. In an array, ribbons with a small gap spoil the result** (`ribbon_arrays.py`). Smooth armchair ribbons fall into three classes by the number `N` of atom rows. Without electron–electron interaction, the class `N = 3p + 2` has a gap of only about 0.1 eV at 2 nm, and controlling the width to 0.1 nm still leaves all three classes.

| Mean width ± spread | All ribbons together, on/off | Without the class `3p + 2` |
|---|---|---|
| 3.5 ± 0.4 nm | 1×10¹ | 3×10² |
| 2.0 ± 0.2 nm | 2×10¹ | 5×10³ |
| 1.5 ± 0.2 nm | 2×10¹ | 3×10⁴ |

**This model is probably too pessimistic.** [Wang et al. 2008](https://web.stanford.edu/group/dailab/Reprint/135.%20Room-Temperature%20All-Semiconducting%20Sub-10-nm%20Graphene%20Nanoribbon%20Field-Effect%20Transistors.pdf) measured about 40 ribbons below 10 nm and found all of them semiconducting. [GW calculations](https://ar5iv.arxiv.org/html/0706.1589) for ribbons in vacuum give the smallest class 0.6 eV at 2 nm instead of 0.1 eV; a ribbon on an insulator should lie in between.

## Can the small-gap ribbons be burnt away? / ギャップの小さい帯だけを焼き切れるか

Metallic carbon nanotubes are removed from [transistor arrays](https://pubs.rsc.org/en/content/articlehtml/2014/nr/c4nr01690d) by holding the others off with the gate and raising the drain voltage. `burn_array.py` asks whether the same works for ribbons: 3,000 random ribbons, tunnelling leakage through the wide-gap ones, self-heating, and breakdown at 600 °C as [measured for wider ribbons](https://arxiv.org/abs/1104.1241). Gaps are taken from the LDA fits (pessimistic), the GW fits (optimistic) or their mean. All cases are in `burn_results.json`.

Share of ribbons kept when the array reaches an on/off ratio of 10⁴ ("–": not reached):

| Width | Channel | Oxide | Before (LDA / mean / GW) | Kept: LDA gaps | Kept: mean gaps | Kept: GW gaps |
|---|---|---|---|---|---|---|
| 2.0 nm | 200 nm or less | 15 nm | 2×10¹ / 2×10³ / 1×10⁵ | – | 72 % | no burning needed |
| 2.0 nm | 200 nm | 300 nm | same | 24 % | 74 % | no burning needed |
| 2.0 nm | 50 nm | 90 nm | same | – | 72 % | no burning needed |
| 3.5 nm | 200 nm | 300 nm | 7 / 1×10² / 2×10³ | – | 42 % | 72 % |
| 3.5 nm | 50 nm | 90 nm | same | – | – | 66 % |

- **It works in principle** for ribbons 2 nm wide with a channel of about 200 nm on a thick oxide (90–300 nm), at drain voltages of about 2–4 V and a gate of opposite sign at up to half that voltage. A thick oxide keeps the field at the contacts low, so wide-gap ribbons leak less. 幅2nm、長さ約200nm、厚い絶縁膜なら、原理的には選び分けられます。
- **Short channels are the weak point.** Below about 100 nm the voltage window narrows and more good ribbons are lost.
- With other assumptions (oxide boundary resistance 1–5×10⁻⁸ m²K/W, twice the saturation current, longer mean free path) the result for mean gaps stays at 72–74 %. With LDA gaps it ranges from impossible to 36 %.
- Check against experiment: for the 2 nm wide, 236 nm long ribbon of Wang et al. the model gives 3.1 µA at 1 V; about 4 µA was measured. The leakage is overestimated (model on/off about 10² for a 0.6 eV gap; more than 10⁶ was measured), so real selectivity may be better.

## Correction to the first proposal / 最初の案の訂正

The first version of this page proposed stopping growth on Ge(001) after 6 minutes, at a width of 2.1 nm. **That does not work as it stands:** in the [same paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC9151757/) those ribbons are only 13 ± 4.5 nm long. Ribbons 3.5 nm wide are 72 ± 26 nm long. Burning needs about 200 nm. 幅2.1nmの帯は長さが約13nmしかなく、そのままでは使えません。

**The missing piece is length: ribbons about 2 nm wide and about 200 nm long, with straight edges.** The next section looks at one way to get there.

## Grow long, then trim / 長く育ててから細く削る

**A suitable starting ribbon already exists.** [Growth on a 3 µm germanium film on a silicon wafer](https://par.nsf.gov/servlets/purl/10111508) (910 °C, CH₄ and H₂, 3 hours) gave a ribbon about 5 nm wide and 200 nm long, with edges that deviate by at most 0.24 nm over 10 nm. It has to lose about 1.5 nm on each side. 幅約5nm、長さ約200nmの帯は、シリコン基板上のゲルマニウム膜で既に作られています。

Data: `trimmed_200nm.json` (transmission of each ribbon; energies as in `trimmed_transport.py`).

`trim.c` removes edge atoms one pair at a time. Its single free parameter `s` says how much faster atoms leave at an existing notch than from a straight stretch of edge. For `s = 1` it reproduces an exactly solved growth model (`trim_roughness.py`, within about 4 %). `trimmed_transport.py` then computes the current through the trimmed ribbons, in the pessimistic model without electron–electron interaction.

Ribbons 2 nm wide on average, 200 nm long, 16 samples per row:

| `s` | Mean straight stretch of edge | On-conductance, 2e²/h (median) | On/off, all ribbons together |
|---|---|---|---|
| 1 | 0.4 nm | below 0.001 | no usable current |
| 10³ | 9 nm | below 0.001 | no usable current |
| 10⁴ | 26 nm | 0.07 | 2×10⁶ |
| 10⁵ | 61 nm | 0.3 | 2×10⁶ |

- **The target is `s` of about 10⁴ or more**, which means straight stretches of about 25 nm or longer after trimming. At 800 °C this needs an activation energy about 0.85 eV higher on a straight edge than at a notch (0.7 eV at 600 °C). 削ったあとに、まっすぐな縁が平均25nm以上続くことが目標です。
- **Rare steps in the edge help.** A ribbon 200 nm long then contains stretches of different classes, and the stretch with the largest gap blocks the off-current. No ribbon in these samples was left with a small gap, so burning would not be needed. This may also be why measured ribbons were all semiconducting. With 40 nm channels the effect is weaker: some ribbons still leak, and the array reaches only about 10².
- **Known gases may not reach the target.** O₂ with NH₃ was [described as isotropic](https://arxiv.org/abs/1007.3226), and Raman spectra showed rougher edges afterwards, though that experiment started from rough edges. In [molecular-beam oxidation](https://par.nsf.gov/servlets/purl/10507541) near 1000 °C, armchair atoms were removed first. Both point to a small `s`.
- **No ordinary gas is a clear answer.** [Energies for oxygen-, hydrogen- and non-terminated edges](edges/README.md): only an edge with nothing attached favours widening an existing notch by enough. 縁に何も付かない場合だけが、条件を満たす可能性を残します。
- **Reversing the growth in H₂ is not a shortcut.** Growth is about 40 times faster in length than in width. If removal has the same ratio, trimming 3 nm of width costs about 120 nm of length.

**Cheapest first test:** trim 5 nm ribbons on germanium with different gases and temperatures, and measure the length of straight stretches with a scanning tunnelling microscope. No transistor is needed. 最初の試験は、削った帯のまっすぐな部分の長さを顕微鏡で測るだけで済みます。

## Not included / 扱っていないこと

Transfer residue, charged impurities, contact variations beyond a simple spread, damage to neighbours by the field of a broken ribbon (in nanotube arrays this appears [below 120 nm spacing](https://arxiv.org/abs/1101.4040)), and edge roughness in the burning calculation. In the trimming calculation: loss of phase coherence, which should raise the on-current of the rougher ribbons; removal of single atoms, facets in other directions, and any influence of the substrate on `s`, which is not known from experiment.
