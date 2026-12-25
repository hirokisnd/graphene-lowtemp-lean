"""Can a voltage pulse burn small-gap graphene ribbons and spare wide-gap ones?

Off-state current: Landauer with WKB tunnelling (two-band dispersion) through the potential of an undoped channel
above a gate at depth tox (Laplace equation solved on a grid, coplanar source and drain).
Scattering is ignored, so leakage of the wide-gap ribbons is overestimated.
Burning: 1-D heat equation with loss to the oxide, metal contacts at room temperature, breakdown at 600 C.
"""

import numpy as np

HV = 0.658 * 0.95  # hbar v, eV nm
G0 = 7.748e-5  # 2e^2/h, one spin-degenerate mode (S)


def potential(L, tox, n=241):
    """surface potential shape functions (gate, drain) for coplanar contacts on an oxide: x in (0,L)"""
    nx = n
    x = np.linspace(-1.0 * max(L, 2 * tox), L + 1.0 * max(L, 2 * tox), 3 * nx)
    h = x[1] - x[0]
    ny = max(12, min(120, int(tox / h)))
    y = np.linspace(0, tox, ny)
    hy = y[1] - y[0]
    up = max(20, int(2 * min(tox, L) / hy))  # vacuum above, height ~2 tox
    import scipy.sparse as sp
    from scipy.sparse.linalg import splu

    NY = ny + up
    N = len(x) * NY
    I = lambda i, j: i * NY + j
    eps = lambda j: 3.9 if j < ny - 1 else 1.0
    r, c, v = [], [], []
    fix = {}
    for i in range(len(x)):
        for j in range(NY):
            k = I(i, j)
            if j == 0:
                fix[k] = 0
                continue
            if j == ny - 1 and (x[i] <= 0 or x[i] >= L):
                fix[k] = 1 if x[i] <= 0 else 2
                continue
            d = 0
            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                a, b = i + di, j + dj
                if not (0 <= a < len(x) and b < NY):
                    continue
                e = (eps(min(j, b)) if dj else 0.5 * (eps(j - 1) + eps(j))) / (h * h if di else hy * hy)
                r.append(k)
                c.append(I(a, b))
                v.append(-e)
                d += e
            r.append(k)
            c.append(k)
            v.append(d)
    A = sp.csr_matrix((v, (r, c)), (N, N))
    f = np.array(sorted(fix))
    t = np.array([fix[k] for k in f])
    u = np.setdiff1d(np.arange(N), f)
    lu = splu(A[u][:, u].tocsc())
    out = []
    for w in (0, 2):
        b = np.zeros(N)
        b[f[t == w]] = 1
        s = b.copy()
        s[u] = lu.solve(-A[u][:, f] @ b[f])
        out.append(np.interp(np.linspace(0, L, 401), x, s.reshape(len(x), NY)[:, ny - 1]))
    return np.linspace(0, L, 401), out[0], out[1]


def current(gaps, P, Vg, Vd, T=300.0, phi=0.5, nsub=3):
    """A. phi: position of the contact Fermi level above the valence edge, as share of the gap (0 = hole contact)."""
    x, sg, sd = P
    dx = x[1] - x[0]
    kT = 8.617e-5 * T
    tot = 0.0
    U = -(sg * Vg + sd * Vd)  # electron energy of the band centre, before contact alignment
    for m, Eg in enumerate(gaps):
        U0 = U + (phi - 0.5) * gaps[0] * -1.0  # Fermi level at (phi-.5)*Eg relative to midgap => midgap at -(phi-.5)*Eg
        E = np.linspace(-abs(Vd) - 12 * kT, 12 * kT, 700) if Vd >= 0 else np.linspace(-12 * kT, abs(Vd) + 12 * kT, 700)
        d = (Eg / 2) ** 2 - (E[:, None] - U0[None]) ** 2
        k = np.sqrt(np.clip(d, 0, None)) / HV
        Tr = np.exp(-2 * k.sum(1) * dx)
        f = lambda e: 1 / (1 + np.exp(np.clip(e / kT, -60, 60)))
        tot += G0 * np.trapezoid(Tr * (f(E) - f(E + Vd)), E)
    return abs(tot)


def g_ox(W, tox, Rc=3e-8, k=1.4):  # W/m/K (Liao et al., PRL 2011, eq. 3); nm in
    W, t = W * 1e-9, tox * 1e-9
    return 1 / (1 / (np.pi * k / np.log(6 * (t / W + 1)) + k * W / t) + Rc / W)


def dT_per_W(L, W, tox, kth=100.0, Rc=3e-8):  # peak heating per watt of uniform dissipation
    g = g_ox(W, tox, Rc)
    LH = np.sqrt(kth * W * 1e-9 * 0.34e-9 / g)
    l = L * 1e-9
    return (1 - 1 / np.cosh(l / 2 / LH)) / (g * l)


def on_current(Vd, L, mfp, Rc=6e3, Imax=None, W=2.0):
    Imax = Imax or 6e-6 * W / 2
    I = Vd / (Rc + (1 + L / mfp) / G0)
    return I / np.sqrt(1 + (I / Imax) ** 2)


if __name__ == "__main__":
    print("thermal check: 20 nm x 510 nm, 300 nm oxide: P_BD uW", 575 / dT_per_W(510, 20, 300) * 1e6)
    P = potential(236, 10)
    print(
        "Wang 2008 device Eg .55,.9: off current at Vds .5 best Vg",
        {
            e: min(current([e, 2 * e], P, v, -0.5, phi=0.2) for v in np.arange(-0.6, 1.01, 0.1))
            for e in (0.3, 0.45, 0.6)
        },
        "on",
        on_current(1.0, 236, 12),
    )
    for L, tox in ((50, 15), (200, 15), (200, 90), (200, 300), (500, 90), (500, 300)):
        P = potential(L, tox)
        r = dT_per_W(L, 2, tox)
        Pb = 575 / r
        V = np.linspace(0.2, 30, 400)
        Vb = V[np.argmax(V * on_current(V, L, 50) > Pb)]
        print(
            L,
            tox,
            "P_b uW %.1f V_b %.1f I_b uA %.1f |" % (Pb * 1e6, Vb, Pb / Vb * 1e6),
            *[
                "%.2f:%.0e"
                % (e, min(current([e, 2 * e], P, vg, -Vb, phi=0.3) * Vb / Pb for vg in np.linspace(-Vb, Vb, 17)))
                for e in (0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0)
            ]
        )
