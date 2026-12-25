"""Straight-stretch length of an armchair edge from the anisotropy of growth or etching.

A step runs along the edge at speed v; the edge itself advances at speed w (nm per unit time). In the step model of
trim.c both follow from `s`, so stretch length can be tabulated against v / w. For a ribbon whose ends advance at
the step speed (an assumption), v / w is the ratio of the length rate to the width rate.
Build first: gcc -O2 -o trim trim.c -lm
"""

import numpy as np

from trim_roughness import ROW, trim

COLUMN = 0.213  # nm


def main():
    print("s | v/w | mean straight stretch (nm) | stretch / (v/w) (nm)")
    for s in (1e2, 1e3, 1e4, 1e5):
        ratio, stretch = [], []
        for seed in range(1, 7):
            first, last = trim(40000, s, 1, seed, "dump", 20, 40)
            w = (last[0] - first[0]) * ROW / (last[2] - first[2])
            ratio.append(s * 2 * COLUMN / w)  # one pair leaves per step move, and pairs in a row are two columns apart
            step = np.diff(np.append(last[3:], last[3]))
            stretch.append(40000 * COLUMN / (step == np.roll(step, -1)).sum())
        r, d = np.mean(ratio), np.mean(stretch)
        print(f"{s:.0e} | {r:.1f} | {d:.1f} | {d / r:.2f}")


if __name__ == "__main__":
    main()
