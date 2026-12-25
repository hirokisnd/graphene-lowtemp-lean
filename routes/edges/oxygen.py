"""One O2 (two carbonyls) on an otherwise bare edge: does it matter whether it sits next to a notch?"""

import sys, numpy as np, time
from ase import Atoms
from ase.optimize import FIRE
from ase.io import write
from tblite.ase import TBLite
from notch import CC

N, cells = 8, 6


def build(gone, ox):
    P = []
    top = []
    for j in range(N):
        for c in range(cells):
            if j == N - 1 and c in gone:
                continue
            for d in (0, 1):
                P.append(((3 * c + (1.5 if j % 2 else 0) + d) * CC, j * CC * 0.866, 0.0))
                if j == N - 1 and c == ox:
                    top.append((P[-1][0] + (-0.6 if d == 0 else 0.6), P[-1][1] + 1.1, 0.0))
    A = Atoms(
        "C" * len(P) + "O" * len(top), positions=P + top, cell=[3 * CC * cells, (N - 1) * CC * 0.866 + 14, 14], pbc=True
    )
    A.center(axis=(1, 2))
    A.positions[:, 2] += np.random.default_rng(0).normal(0, 0.05, len(A))
    return A


C = {"one": ({0}, None), "near": ({0}, 1), "far": ({0}, 3), "pair": ({0, 1}, None), "apart": ({0, 3}, None)}
E = {}
for k in C:
    t = time.time()
    A = build(*C[k])
    A.calc = TBLite(method="GFN1-xTB", verbosity=0, electronic_temperature=1000.0)
    o = FIRE(A, logfile=None)
    ok = o.run(fmax=0.05, steps=250)
    E[k] = A.get_potential_energy()
    O = [i for i, s in enumerate(A.symbols) if s == "O"]
    nn = [round(float(np.sort(A.get_distances(i, range(len(A)), mic=True))[1]), 2) for i in O]
    A.calc = None
    write(f"ox_{k}.xyz", A)
    print(k, round(E[k], 3), ok, "C-O", nn, round(time.time() - t), flush=True)
print(
    "start-up",
    E["apart"] - E["pair"],
    "= O2 prefers notch by",
    E["far"] - E["near"],
    "+ CO leaves easier at notch by",
    (E["apart"] - E["far"]) - (E["pair"] - E["near"]),
)
