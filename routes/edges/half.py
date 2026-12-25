import sys, numpy as np, time
from ase import Atoms
from ase.optimize import FIRE
from ase.io import write
from tblite.ase import TBLite
import notch

k = sys.argv[1]
t = time.time()
if k in ("F", "OH", "Cl"):
    n = int(sys.argv[2])
    A = notch.build(8, 6, n, k)
    nm = f"{k}{n}"
else:
    # dimer 0 is gone; one atom of dimer c is gone as well
    c, d = int(sys.argv[2]), int(sys.argv[3])
    P = []
    for j in range(8):
        for e in range(6):
            for q in (0, 1):
                if j == 7 and (e == 0 or (e, q) == (c, d)):
                    continue
                P.append(((3 * e + (1.5 if j % 2 else 0) + q) * notch.CC, j * notch.CC * 0.866, 0.0))
    A = Atoms("C" * len(P), positions=P, cell=[18 * notch.CC, 7 * notch.CC * 0.866 + 14, 14], pbc=True)
    A.center(axis=(1, 2))
    A.positions[:, 2] += np.random.default_rng(0).normal(0, 0.05, len(A))
    nm = f"half{c}{d}"
A.calc = TBLite(method="GFN1-xTB", verbosity=0, electronic_temperature=1000.0)
o = FIRE(A, logfile=None)
ok = o.run(fmax=0.05, steps=250)
print(nm, round(A.get_potential_energy(), 3), ok, round(time.time() - t), flush=True)
A.calc = None
write(f"x_{nm}.xyz", A)
