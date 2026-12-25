"""Cheap pre-relaxation with GFN1-xTB in a supercell (Gamma point)."""

import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time, numpy as np
from relax import make
from tblite.ase import TBLite
from ase.filters import FrechetCellFilter
from ase.optimize import BFGS
from ase.io import write

name = sys.argv[1]
k = [int(x) for x in sys.argv[2:6]]
A = make(k, sys.argv[6])
n = len(A)
rng = np.random.default_rng(1)
A.positions[:, 2] += rng.normal(0, 0.04, n)
L = A.cell.lengths()[:2]
r = [max(1, int(np.ceil(11 / l))) for l in L]
B = A * (r[0], r[1], 1)
B.calc = TBLite(method="GFN1-xTB", verbosity=0)
t = time.time()
o = BFGS(FrechetCellFilter(B, mask=[1, 1, 0, 0, 0, 1]), logfile=None, maxstep=0.1)
ok = o.run(fmax=0.03, steps=80)
C = B[:n]
C.set_cell([B.cell[0] / r[0], B.cell[1] / r[1], B.cell[2]])
C.calc = None
write(name + "_pre.json", C)
print(
    name,
    C.get_chemical_formula(),
    r,
    ok,
    o.nsteps,
    round(time.time() - t),
    "s thick",
    round(float(np.ptp(C.positions[:, 2])), 2),
    "cell area ratio",
    round(float(np.linalg.det(C.cell) / np.linalg.det(A.cell)), 3),
)
