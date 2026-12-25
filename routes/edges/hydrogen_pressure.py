"""H2 pressure below which armchair edges lose their hydrogen. JANAF: G(T)-H(0) of H2 at 1 bar, kJ/mol (from S and enthalpy increments)."""

import numpy as np

eb = -804.4
eh = -934.581
h2 = -6.4654
d = (eb + 12 * h2 - eh) / 24  # eV per H
for T, S, H in ((900, 163.051, 17.676), (1000, 166.216, 20.680), (1100, 169.112, 23.719), (1200, 171.790, 26.797)):
    mu = ((H + 8.467) - T * S / 1e3) / 96.485  # per H2 relative to 0 K
    zpe = 0.27 / 2
    vib = 0.30  # zero-point: H2 0.27 eV, C-H ~0.30 eV per H (estimate)
    dd = d + zpe - vib
    print(T, "K", round(d, 2), "eV/H  log10 p/bar =", round((-2 * dd - mu) / (8.617e-5 * T * np.log(10)), 1))
