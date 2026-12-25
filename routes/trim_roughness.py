"""Roughness of an armchair edge after trimming, and a check of trim.c against an exact result.

Build first: gcc -O2 -o trim trim.c -lm
"""
import os
import subprocess

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROW = 0.123  # nm


def trim(*args):
    out = subprocess.check_output([os.path.join(HERE, "trim"), *map(str, args)], text=True)
    return [np.array(line.split(), float) for line in out.splitlines()]


def main():
    # s = 1 is the single-step growth model: height variance = 0.638 (t/2)^(2/3) for a flat start.
    rows = np.array(trim(40000, 1, 6, 1, "time", 100, 1000, 5000))
    for t in (100, 1000, 5000):
        variance = (rows[rows[:, 0] == t][:, 1] ** 2).mean()
        print(f"check at time {t}: variance {variance:.1f}, exact {0.638 * (t / 2) ** (2 / 3):.1f}")
    print("s | rms roughness (nm) after removing 1 and 2 nm | mean straight stretch (nm) after 1.5 nm")
    for s in (1, 1e2, 1e3, 1e4, 1e5, 1e6):
        rows = np.array(trim(940, s, 300, 3, 1 / ROW, 2 / ROW))
        rough = [np.sqrt((rows[i::2, 1] ** 2).mean()) * ROW for i in (0, 1)]
        breaks = []
        for line in trim(940, s, 60, 5, "dump", 1.5 / ROW):
            step = np.diff(np.append(line[3:], line[3]))
            breaks.append((step == np.roll(step, -1)).sum())
        print(f"{s:.0e} | {rough[0]:.2f} {rough[1]:.2f} | {200 / np.mean(breaks):.1f}")


if __name__ == "__main__":
    main()
