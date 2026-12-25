"""Check of masses: band energies on rays from the edge, LCAO dzp and plane waves. args: name mode(lcao|pw)"""

import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read
import json

name, mode = sys.argv[1:3]
A = read(name + ".json")
A.calc = None
b = json.load(open(name + "_bands.json"))
m = dict(mode="lcao", basis="dzp", h=0.18) if mode == "lcao" else dict(mode=PW(500))
g = GPAW(
    **m,
    xc="PBE",
    kpts={"size": kpts(A, 2.5 if mode == "pw" else 3.5), "gamma": True},
    occupations=FermiDirac(0.01),
    txt=None,
    convergence={"density": 1e-5},
    symmetry="off"
)
A.calc = g
A.get_potential_energy()
nv = int(round(g.get_number_of_electrons())) // 2
B = 2 * np.pi * np.linalg.inv(A.cell[:2, :2]).T
out = {}
kv, kc = np.array(b["v"]["k"]), np.array(b["c"]["k"])
th = np.arange(6) * np.pi / 6 if mode == "lcao" else np.arange(3) * np.pi / 3
R = (0.01, 0.02, 0.04, 0.08) if mode == "lcao" else (0.03,)


def eig(K):
    c = g.fixed_density(
        kpts=np.c_[K, np.zeros(len(K))],
        symmetry="off",
        txt=None,
        nbands=nv + 6,
        convergence={"bands": nv + 2, "eigenstates": 1e-7},
    )
    return np.array([c.get_eigenvalues(kpt=i)[nv - 3 : nv + 3] for i in range(len(K))])


for lab, k, s, j in (("v", kv, -1, 2), ("c", kc, 1, 3)):
    u = np.array([r * np.array([np.cos(t), np.sin(t)]) for r in R for t in th]) @ np.linalg.inv(B)
    E = eig(np.vstack([[k], k + u, k - u]))
    n = len(u)
    e = s * E[:, j]
    c = (e[1 : n + 1] + e[n + 1 :] - 2 * e[0]).reshape(len(R), -1) / np.array(R)[:, None] ** 2
    out[lab] = E[0, j]
    print(
        "STAR",
        name,
        mode,
        lab,
        "edge",
        np.round(E[0], 3),
        "\n STAR 1/m",
        *[(r, np.round(x / 7.62, 2).tolist()) for r, x in zip(R, c)],
        sep=" ",
        flush=True
    )
print("STAR gap", name, mode, round(out["c"] - out["v"], 3), flush=True)
