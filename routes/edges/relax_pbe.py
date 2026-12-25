import sys, numpy as np, time
from ase.io import read, write
from ase.optimize import BFGSLineSearch, BFGS
from gpaw import GPAW, FermiDirac

X, n, sp = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "s"
t = time.time()
A = read(f"{X}_8_6_{n}.xyz")
A.cell[1, 1] -= 4
A.cell[2, 2] = 9
A.pbc = True
A.center(axis=(1, 2))
if sp:
    D = A.get_all_distances(mic=True)
    z = ((D < 1.65) & (D > 0.1)).sum(1)
    A.set_initial_magnetic_moments(np.where(z < 3, 1.0, 0.0))
A.calc = GPAW(
    mode="lcao",
    basis="dzp",
    h=0.2,
    xc="PBE",
    spinpol=sp,
    kpts=(1, 1, 1),
    occupations=FermiDirac(0.05),
    txt=f"relax_{X}_{n}{sys.argv[3]}.txt",
    convergence={"density": 1e-3, "energy": 1e-3},
    symmetry="off",
)


def log():
    print(
        "R",
        X,
        n,
        sys.argv[3],
        o.nsteps,
        "%.3f" % A.get_potential_energy(),
        "%.2f" % np.linalg.norm(A.get_forces(), axis=1).max(),
        round(time.time() - t),
        flush=True,
    )


o = BFGS(A, logfile=None, maxstep=0.1)
o.attach(log)
ok = o.run(fmax=0.1, steps=40)
write(f"relaxed_{X}_{n}{sys.argv[3]}.xyz", A)
print("END", X, n, sys.argv[3], A.get_potential_energy(), ok, flush=True)
