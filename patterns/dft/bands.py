"""Gap and effective masses at the relaxed geometry (LCAO dzp, PBE). args: name [xc]"""

import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relax import *
from ase.io import read
import os, json
from scipy.optimize import minimize

name = sys.argv[1]
f = name + ".json" if os.path.exists(name + ".json") else name + ".traj"
A = read(f)
A.calc = None
t = time.time()
g = GPAW(
    mode="lcao",
    basis="dzp",
    h=0.18,
    xc="PBE",
    kpts={"size": kpts(A, 3.5), "gamma": True},
    occupations=FermiDirac(0.01),
    txt=name + "_b.txt",
    convergence={"density": 1e-5},
    symmetry="off",
)
A.calc = g
A.get_potential_energy()
ne = int(round(g.get_number_of_electrons()))
nv = ne // 2
B = 2 * np.pi * np.linalg.inv(A.cell[:2, :2]).T


def eig(K):
    c = g.fixed_density(kpts=np.c_[K, np.zeros(len(K))], symmetry="off", txt=None, nbands=nv + 4)
    return np.array([c.get_eigenvalues(kpt=i)[nv - 1 : nv + 1] for i in range(len(K))])


N = 18
q = np.stack(np.meshgrid(np.arange(N) / N, np.arange(N) / N, indexing="ij"), -1).reshape(-1, 2)
q = np.array([x for x in q if (x[0] <= 0.5)])
E = eig(q)
out = dict(name=name, formula=A.get_chemical_formula(), mesh=[q.tolist(), E.tolist()])
res = {}
for lab, b, s in (("v", 0, -1), ("c", 1, 1)):
    k = q[np.argmin(s * E[:, b])]
    for h in (0.6 / N, 0.15 / N):
        d = np.array([(i, j) for i in range(-2, 3) for j in range(-2, 3)]) * h / 2
        K = k + d
        e = s * eig(K)[:, b]
        k = K[np.argmin(e)]
    r = 0.02
    th = np.arange(8) * np.pi / 8
    u = r * np.stack([np.cos(th), np.sin(th)], 1)
    uf = u @ np.linalg.inv(B)
    e = s * eig(np.vstack([[k], k + uf, k - uf]))[:, b]
    c = (e[1:9] + e[9:] - 2 * e[0]) / r**2
    res[lab] = dict(
        k=k.tolist(), E=float(s * e[0]), m=[float(7.62 / max(c.max(), 1e-9)), float(7.62 / max(c.min(), 1e-6))]
    )
i = np.argmin(E[:, 1] - E[:, 0])
out.update(res, gap=res["c"]["E"] - res["v"]["E"], direct=float((E[:, 1] - E[:, 0]).min()))
json.dump(out, open(name + "_bands.json", "w"))
print(
    "BND",
    name,
    out["formula"],
    "gap %.3f direct %.3f" % (out["gap"], out["direct"]),
    "v",
    res["v"],
    "c",
    res["c"],
    round(time.time() - t),
    "s",
    flush=True,
)
