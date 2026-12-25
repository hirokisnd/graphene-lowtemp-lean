import sys, os
import numpy as np, time
from ase.io import read
from ase.optimize import BFGS
from gpaw import GPAW, FermiDirac

X, n = sys.argv[1], int(sys.argv[2])
sp = len(sys.argv) > 3
t = time.time()
A = read(f"{X}_8_6_{n}.xyz")
A.cell[1, 1] -= 4
A.cell[2, 2] = 9
A.pbc = True
A.center(axis=(1, 2))
if sp:
    D = A.get_all_distances(mic=True)
    z = ((D < 1.65) & (D > 0.1)).sum(1)
    A.set_initial_magnetic_moments(np.where(z < 3, 1.0, 0.0) * np.array([s == "C" for s in A.get_chemical_symbols()]))
A.calc = GPAW(
    mode="lcao",
    basis="dzp",
    h=0.2,
    xc="PBE",
    spinpol=sp,
    kpts=(1, 1, 1),
    occupations=FermiDirac(0.05),
    txt=f'pbe_{X}_{n}{"s" if sp else ""}.txt',
    convergence={"density": 1e-3, "energy": 1e-3},
    symmetry="off",
)
e = A.get_potential_energy()
f = np.abs(A.get_forces()).max()
print(
    "PBE",
    X,
    n,
    "spin" if sp else "",
    e,
    "fmax %.2f" % f,
    "M %.2f" % A.get_magnetic_moment() if sp else "",
    round(time.time() - t),
    "s",
    flush=True,
)
