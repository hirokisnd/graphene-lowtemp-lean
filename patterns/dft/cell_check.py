import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read

n = sys.argv[1]
ec = float(sys.argv[2])
A = read(n + ".json")
A.calc = None
C = A.cell.copy()
e = []
S = (-0.012, 0, 0.012)
for s in S:
    A.set_cell(C @ np.diag([1 + s, 1 + s, 1]), scale_atoms=True)
    A.calc = GPAW(
        mode=PW(ec),
        xc="PBE",
        kpts={"size": kpts(A, 1.8), "gamma": True},
        occupations=FermiDirac(0.03),
        txt=None,
        convergence={"density": 1e-4, "eigenstates": 1e-5},
    )
    e.append(A.get_potential_energy())
p = np.polyfit(S, e, 2)
print("EOS", n, ec, np.round(np.array(e) - e[1], 4), "min strain %.4f" % (-p[1] / 2 / p[0]), flush=True)
