"""Atoms of a pattern with ideal positions. Run directly to list gapped patterns whose holes have room for hydrogen."""

import sys, csv, numpy as np, itertools
import os

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from verify import build, A1, A2

CC, CH = 1.42, 1.09


def structure(a, b, d, mask):
    m = a * d
    cells = [(x, y) for y in range(d) for x in range(a)]
    S = np.array([a * A1, b * A1 + d * A2])
    C = []
    for i, (x, y) in enumerate(cells):
        p = x * A1 + y * A2
        if mask >> i & 1:
            C.append((p + [1, 0], 1))
        if mask >> (m + i) & 1:
            C.append((p, -1))
    P = np.array([c[0] for c in C])
    dl = [A1 - [1, 0], A2 - [1, 0], np.array([-1.0, 0])]
    im = np.array([i * S[0] + j * S[1] for i in range(-6, 7) for j in range(-6, 7)])
    H = []
    for p, s in C:
        for v in dl:
            q = p + s * v
            if np.min(np.linalg.norm(P[:, None] + im - q, axis=2)) > 1e-6:
                H.append(p * CC + s * v * CH)
    return S * CC, P * CC, np.array(H).reshape(-1, 2)


if __name__ == "__main__":
    for r in csv.DictReader(open(os.path.join(os.path.dirname(HERE), "patterns.csv"))):
        if r["status"] != "gapped":
            continue
        k = [int(r[c]) for c in ("a", "b", "d", "mask")]
        S, P, H = structure(*k)
        im = np.array([i * S[0] + j * S[1] for i in range(-6, 7) for j in range(-6, 7)])
        D = np.linalg.norm(H[:, None, None] + im - H[None, :, None], axis=3)
        D[D < 1e-6] = 9
        if D.min() > 1.4:
            print(*k, "gap", r["gap_eV"], "eV, C", len(P), "H", len(H), "closest H-H", round(D.min(), 2))
