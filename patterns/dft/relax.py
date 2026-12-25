"""Relax one pattern (atoms and in-plane cell, PBE). args: name a b d mask term(H|N) [ecut]"""

import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time, numpy as np
from geometry import structure, CH
from ase import Atoms
from ase.parallel import paropen, world
from ase.filters import FrechetCellFilter
from ase.optimize import BFGS
from ase.io import write
from ase.calculators.calculator import Calculator
from gpaw import GPAW, PW, FermiDirac
from ase.build import niggli_reduce


def make(k, term, vac=11.0):
    S, P, H = structure(*k)
    n = len(P)
    # shortest 2D cell
    v, w = S
    while True:
        if v @ v > w @ w:
            v, w = w, v
        q = round((w @ v) / (v @ v))
        w = w - q * v
        if q == 0:
            break
    if v[0] * w[1] - v[1] * w[0] < 0:
        w = -w
    if term == "H":
        sym = "C" * n + "H" * len(H)
        X = np.vstack([P, H])
    else:
        im = np.array([i * S[0] + j * S[1] for i in range(-6, 7) for j in range(-6, 7)])
        und = [any(np.linalg.norm(h + im - p, axis=1).min() < CH + 1e-3 for h in H) for p in P]
        sym = ["N" if u else "C" for u in und]
        X = P
    A = Atoms(sym, positions=np.c_[X, np.full(len(X), vac / 2)], cell=[[*v, 0], [*w, 0], [0, 0, vac]], pbc=True)
    A.wrap()
    return A


class Pulay(Calculator):
    """Adds the Pulay term c*ln(V), c = (2/3) Ecut dE/dEcut, so that stress matches fixed-cutoff energies."""

    implemented_properties = ["energy", "forces", "stress"]

    def __init__(self, calc, c, V0):
        super().__init__()
        self.dft = calc
        self.c = c
        self.V0 = V0

    def calculate(self, atoms=None, properties=None, system_changes=None):
        super().calculate(atoms, properties, system_changes)
        B = atoms.copy()
        V = B.get_volume()
        self.results = dict(
            energy=self.dft.get_potential_energy(B) + self.c * np.log(V / self.V0),
            forces=self.dft.get_forces(B),
            stress=self.dft.get_stress(B) + self.c / V * np.array([1, 1, 1, 0, 0, 0]),
        )


def kpts(A, dens):
    L = np.linalg.norm(np.linalg.inv(A.cell[:2, :2]), axis=0) * 2 * np.pi
    return tuple(max(1, int(np.ceil(l * dens / 2) * 2)) for l in L) + (1,)


if __name__ == "__main__":
    name = sys.argv[1]
    k = [int(x) for x in sys.argv[2:6]]
    term = sys.argv[6]
    ecut = float(sys.argv[7]) if len(sys.argv) > 7 else 400
    import os
    from ase.io import read

    A = (
        read(name + ".traj")
        if os.path.exists(name + ".traj") and os.path.getsize(name + ".traj")
        else read(name + "_pre.json")
    )
    t = time.time()
    A.calc = GPAW(
        mode=PW(ecut, dedecut="estimate"),
        xc="PBE",
        kpts={"size": kpts(A, 2.5), "gamma": True},
        occupations=FermiDirac(0.03),
        txt=name + ".txt",
        convergence={"density": 1e-4, "eigenstates": 1e-6, "forces": 5e-3},
        symmetry={"point_group": False},
    )
    A.calc = Pulay(A.calc, float(open(name + ".pulay").read()), A.get_volume())
    if len(sys.argv) > 8:
        A.get_potential_energy()
        t1 = time.time()
        A.get_forces()
        t2 = time.time()
        A.get_stress()
        if world.rank == 0:
            print(
                name,
                A.get_chemical_formula(),
                kpts(A, 2.5),
                "scf",
                round(t1 - t),
                "F",
                round(t2 - t1),
                "S",
                round(time.time() - t2),
            )
        sys.exit()
    o = BFGS(
        FrechetCellFilter(A, mask=[1, 1, 0, 0, 0, 1]),
        logfile=name + ".log",
        trajectory=name + ".traj",
        append_trajectory=True,
        maxstep=0.1,
    )
    ok = o.run(fmax=0.04, steps=60)
    write(name + ".json", A)
    if world.rank == 0:
        print(
            name,
            A.get_chemical_formula(),
            "converged",
            ok,
            o.nsteps,
            "steps",
            round(time.time() - t),
            "s thickness",
            round(float(np.ptp(A.positions[:, 2])), 2),
        )
