"""Energy to start a notch in an armchair edge, for different edge terminations.

E(n): ribbon with n neighbouring dimers missing from one edge row. Every removal takes away exactly C2 and leaves the
number of terminating atoms unchanged, so d(n)=E(n+1)-E(n) are directly comparable, and
start-up energy = d(0) - d(n>=1) does not depend on the gas or its pressure.
"""

import sys, time, json, numpy as np
from ase import Atoms
from ase.optimize import BFGS, FIRE
from ase.io import write

CC = 1.42
BL = {"H": 1.09, "O": 1.24, "F": 1.35, "Cl": 1.74, "OH": 1.37}


def sites(N, cells, missing):
    """armchair ribbon, N rows, `cells` periods of 3 CC; the first `missing` dimers of the top row removed"""
    P = []
    for j in range(N):
        for c in range(cells):
            if j == N - 1 and c < missing:
                continue
            for d in (0, 1):
                P.append(((3 * c + (1.5 if j % 2 else 0) + d) * CC, j * CC * np.sqrt(3) / 2))
    return np.array(P)


def build(N, cells, missing, X, seed=0):
    P = sites(N, cells, missing)
    L = 3 * CC * cells
    sym = ["C"] * len(P)
    pos = [(*p, 0.0) for p in P]
    D = P[:, None] - P[None]
    D[..., 0] -= L * np.round(D[..., 0] / L)
    r = np.linalg.norm(D, axis=2)
    nb = (r > 0.1) & (r < 1.5)
    if X:
        for i in np.where(nb.sum(1) == 2)[0]:
            v = sum(D[i, k] for k in np.where(nb[i])[0])
            v = v / np.linalg.norm(v)
            q = P[i] + BL[X] * v
            sym.append(X[0] if X != "Cl" else "Cl")
            pos.append((*q, 0.0))
            if X == "OH":
                q2 = q + 0.97 * np.array(
                    [np.cos(1.2) * v[0] - np.sin(1.2) * v[1], np.sin(1.2) * v[0] + np.cos(1.2) * v[1]]
                )
                sym.append("H")
                pos.append((*q2, 0.0))
    A = Atoms(sym, positions=pos, cell=[L, (N - 1) * CC * 0.866 + 14, 14], pbc=True)
    A.center(axis=(1, 2))
    A.positions[:, 2] += np.random.default_rng(seed).normal(0, 0.05, len(A))
    return A


if __name__ == "__main__":
    from tblite.ase import TBLite

    X = sys.argv[1]
    X = None if X == "bare" else X
    N = int(sys.argv[2])
    cells = int(sys.argv[3])
    E = []
    t = time.time()
    for n in range(cells):
        A = build(N, cells, n, X)
        A.calc = TBLite(method="GFN1-xTB", verbosity=0, electronic_temperature=1000.0)
        o = FIRE(A, logfile=None)
        ok = o.run(fmax=0.05, steps=250)
        E.append(A.get_potential_energy())
        A.calc = None
        write(f"{sys.argv[1]}_{N}_{cells}_{n}.xyz", A)
    d = np.diff(E)
    print(
        sys.argv[1],
        N,
        cells,
        "d(n)-mean(mid):",
        np.round(d - d[1:-1].mean(), 2),
        "start-up %.2f" % (d[0] - d[1:-1].mean()),
        "close-up %.2f" % (d[-1] - d[1:-1].mean()),
        ok,
        round(time.time() - t),
        "s",
        flush=True,
    )
