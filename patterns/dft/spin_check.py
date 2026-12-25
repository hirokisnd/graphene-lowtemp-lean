import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read

n = sys.argv[1]
A = read(n + ".json")
A.calc = None
from ase.neighborlist import neighbor_list

i, j = neighbor_list("ij", A, 1.6)
s = np.zeros(len(A))
S = A.get_chemical_symbols()
s[0] = 1
st = [0]
while st:
    u = st.pop()
    for v in j[i == u]:
        if s[v] == 0 and S[v] != "H":
            s[v] = -s[u]
            st.append(v)
for sp in (False, True):
    B = A.copy()
    B.set_initial_magnetic_moments(0.6 * s if sp else None)
    B.calc = GPAW(
        mode="lcao",
        basis="dzp",
        h=0.2,
        xc="PBE",
        spinpol=sp,
        kpts={"size": kpts(A, 2.5), "gamma": True},
        occupations=FermiDirac(0.02),
        txt=None,
        symmetry={"point_group": False},
    )
    print(
        "SPIN",
        n,
        sp,
        round(B.get_potential_energy(), 4),
        "max moment",
        round(float(abs(B.get_magnetic_moments()).max()), 4) if sp else "",
        flush=True,
    )
