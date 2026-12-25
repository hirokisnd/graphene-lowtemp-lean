import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read
import json

n = sys.argv[1]
A = read(n + ".json")
A.calc = None
z0 = A.positions[:, 2].mean()
A.positions[:, 2] += A.cell[2, 2] / 2 - z0
b = json.load(open(n + "_bands.json"))
g = GPAW(
    mode="lcao",
    basis="dzp",
    h=0.2,
    xc="PBE",
    kpts={"size": kpts(A, 2.5), "gamma": True},
    occupations=FermiDirac(0.01),
    txt=None,
    symmetry="off",
)
A.calc = g
A.get_potential_energy()
nv = int(round(g.get_number_of_electrons())) // 2
for lab, j in (("v", nv - 1), ("c", nv)):
    c = g.fixed_density(kpts=[b[lab]["k"] + [0]], symmetry="off", txt=None, nbands=nv + 4)
    E = c.get_eigenvalues(kpt=0)
    for d in (-1, 0, 1):
        p = abs(c.get_pseudo_wave_function(band=j + d, kpt=0, periodic=True)) ** 2
        s = p.sum((0, 1))
        m = len(s) // 2
        print("PI", n, lab, d, round(E[j + d], 3), "plane/max", round(float(s[m] / s.max()), 3), flush=True)
