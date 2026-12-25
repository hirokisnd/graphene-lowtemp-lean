# Which gas trims an armchair edge and keeps it straight? / どのガスなら縁をまっすぐ残せるか

**No ordinary gas tested here clearly meets the target.** The start-up energy is how much more it costs to remove the first pair of carbon atoms from a straight armchair edge than the next pair beside the notch. The [trimming simulation](../README.md) needs about 0.7 eV at 600 °C or 0.85 eV at 800 °C.

| Edge | Start-up energy (PBE) | Meaning |
|---|---|---|
| Every edge atom carries oxygen | −1.5 eV | New notches open more easily than old ones widen: the edge roughens |
| Every edge atom carries hydrogen | −0.1 eV | No preference: the edge roughens |
| Nothing attached | +1.05 eV | Enough on paper, if the energies set the rates |

酸素で覆われた縁は荒れ、水素で覆われた縁は中立、何も付かない縁だけが必要な値を上回ります。

These are reaction energies, not barriers, so they are not rates. `results.csv` has every value and method.

## Why a bare edge is hard to use

- **Hydrogen has to be almost absent.** By these energies, a free edge loses its hydrogen only below about 10⁻¹¹ bar of H₂ at 830 °C (`hydrogen_pressure.py`; vibrations are a rough estimate, so expect an error of a few powers of ten). A substrate that binds the edge could relax this; that was not calculated.
- **A little oxygen does not solve it.** One O₂ molecule on a bare edge does not seek out the notch (it prefers the straight part by 0.1 eV). CO leaves the notch 1.27 eV more easily, but that helps only if oxygen can leave or move before it takes carbon away. If every arriving molecule removes carbon where it lands, the advantage is lost.
- **CO₂ is likely to have the same problem.** [Pore widening in CO₂](https://infoscience.epfl.ch/record/292935?ln=en) was reported to be limited by CO₂ binding (2.71 eV), so arrival is the slow step. Edge straightness was not reported in the abstract.
- **The advantage may be smaller than 1 eV.** If atoms leave one at a time, the first differs by only 0.23 eV between straight edge and notch; the rest comes with the second atom.

## A check that uses only published growth data

In the step model, mean straight stretch = 0.12 nm × (step speed along the edge ÷ speed of the edge itself) (`../aspect_ratio.py`, constant from `s` = 10² to 10⁵). If the ends of a ribbon advance at the step speed, that ratio is the length rate divided by the width rate.

| Length rate ÷ width rate | Straight stretch | `s` |
|---|---|---|
| 40 (typical on germanium) | 5 nm | about 250 |
| 70 (highest aspect ratio in [this study](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC4918381/)) | 8 nm | about 750 |
| 250 (needed) | 30 nm | 10⁴ |

So growth on germanium, and removal by its exact reverse, falls short by a factor of about 4 to 6 in this ratio. This is an estimate: the equal-speed assumption is untested. The useful part is that the ratio can be measured with an electron microscope, without atomic resolution. ゲルマニウム上での成長の逆反応で削る場合、長さと幅の速さの比が、必要な値の4分の1から6分の1ほどしかありません。

## Method and limits

Ribbon 8 rows wide, 6 periods long, one edge row removed pair by pair (`notch.py`), relaxed with GFN1-xTB; PBE in GPAW (double-zeta polarized orbitals, Γ point). Removing C₂ leaves the number of attached atoms unchanged, so the start-up energy does not depend on gas pressure. Fluorine, hydroxyl and chlorine runs did not finish and are not reported. Substrates, reaction barriers and mixed coverage are not included.
