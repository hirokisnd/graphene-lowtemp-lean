import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read

n = sys.argv[1]
A = read(n + "_pre.json")
e = []
for ec in (385, 415):
    A.calc = GPAW(
        mode=PW(ec),
        xc="PBE",
        kpts={"size": kpts(A, 1.2), "gamma": True},
        occupations=FermiDirac(0.03),
        txt=None,
        convergence={"density": 1e-3, "eigenstates": 1e-4},
    )
    e.append(A.get_potential_energy())
c = 2 / 3 * 400 * (e[1] - e[0]) / 30
open(n + ".pulay", "w").write(str(c))
print("PUL", n, A.get_chemical_formula(), round(c, 2), flush=True)
