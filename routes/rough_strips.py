"""Room-temperature on/off ratio of graphene strips cut with imperfect edges.
Nearest-neighbour model, t = 2.7 eV, edge bonds +12 %. Strip along x with armchair edges; wide clean graphene-like
contacts (strip of the same nominal width, metallised by a large self-energy). Coherent transport.
"""

import numpy as np, sys, json
from multiprocessing import Pool

T0 = 2.7
KT = 0.0259


def column_strip(N, cells):
    """sites (x,y) of an N-dimer-line armchair strip, `cells` periods of 3a_cc"""
    P = []
    for c in range(cells):
        for j in range(N):
            xs = (0.0, 1.0) if j % 2 == 0 else (1.5, 2.5)
            for x in xs:
                P.append((3 * c + x, j * np.sqrt(3) / 2))
    return np.array(P)


def edges(rng, L, sigma, corr):
    """correlated Gaussian edge profile (unit a_cc) sampled every 0.5"""
    n = int(L * 2) + 4
    g = rng.normal(size=n + 400)
    x = np.arange(-200, 200) * 0.5
    k = np.exp(-2 * (x / corr) ** 2)
    h = np.convolve(g, k, "same")[200 : 200 + n]
    return h / np.sqrt((k**2).sum()) * sigma


def sample(a):
    W, sig, seed, Lnm = a  # W, sigma in nm
    acc = 0.142
    rng = np.random.default_rng(seed)
    cells = int(Lnm / acc / 3)
    pad = int(np.ceil(4 * sig / acc / (np.sqrt(3) / 2))) + 2 if sig else 1
    N = int(round(W / acc / (np.sqrt(3) / 2))) + 2 * pad
    P = column_strip(N, cells)
    yc = (N - 1) * np.sqrt(3) / 4
    # random sub-lattice offset of the mask: mean width cannot be controlled better than one row
    off = rng.uniform(-0.5, 0.5) * np.sqrt(3) / 2
    w = W / acc
    e1 = edges(rng, 3 * cells, sig / acc, 2 / acc)
    e2 = edges(rng, 3 * cells, sig / acc, 2 / acc)
    i = (P[:, 0] * 2).astype(int)
    keep = (P[:, 1] > yc + off - w / 2 + e1[i]) & (P[:, 1] < yc + off + w / 2 + e2[i])
    cell = (P[:, 0] // 3).astype(int)
    idx = np.arange(len(P)).reshape(cells, -1)
    from scipy.spatial import cKDTree

    pr = cKDTree(P).query_pairs(1.01, output_type="ndarray")
    while True:  # atoms with <2 bonds fall off (hydrogen-terminated otherwise)
        q = pr[keep[pr[:, 0]] & keep[pr[:, 1]]]
        deg = np.bincount(q.ravel(), minlength=len(P))
        bad = keep & (deg < 2)
        if not bad.any():
            break
        keep &= ~bad
    h = np.where((deg[q[:, 0]] == 2) & (deg[q[:, 1]] == 2), 1.12, 1.0) * T0
    M = idx.shape[1]
    H0 = np.zeros((cells, M, M))
    H1 = np.zeros((cells, M, M))
    loc = np.arange(len(P)) % M
    for (i, j), v in zip(q, h):
        ci, cj = cell[i], cell[j]
        if ci == cj:
            H0[ci, loc[i], loc[j]] = H0[ci, loc[j], loc[i]] = -v
        else:
            if ci > cj:
                i, j, ci, cj = j, i, cj, ci
            H1[ci, loc[i], loc[j]] = -v
    kp = keep.reshape(cells, M)
    H0 += np.einsum("ci,ij->cij", np.where(kp, 0, 1e4), np.eye(M))
    E = np.concatenate([np.arange(0, 0.6, 0.02), np.arange(0.6, 1.31, 0.05)])
    G = np.zeros(len(E))
    # contacts: broad-band metal attached to both end cells
    gam = T0
    S = np.diag(np.full(M, -0.5j * gam))
    for n, e in enumerate(E):
        z = (e + 1e-6j) * np.eye(M)
        g = np.linalg.inv(z - H0[0] - S)
        F = g
        for c in range(1, cells):
            V = H1[c - 1]
            A = z - H0[c] - V.T @ g @ V - (S if c == cells - 1 else 0)
            g = np.linalg.inv(A)
            F = F @ V @ g
        G[n] = gam**2 * (abs(F) ** 2).sum()
    return dict(W=W, sig=sig, seed=seed, L=Lnm, T=G.tolist(), E=E.tolist())


def cond(r, mu):
    E = np.array(r["E"])
    T = np.array(r["T"])
    x = np.linspace(-1.3, 1.3, 2601)
    t = np.exp(np.interp(abs(x), E, np.log(T + 1e-30)))
    f = 1 / (4 * KT * np.cosh((x - mu) / 2 / KT) ** 2)
    return (t * f).sum() * (x[1] - x[0])


if __name__ == "__main__":
    import time

    t = time.time()
    r = sample((2.0, 0, 0, 20.0))
    print(cond(r, 0), cond(r, 0.6), time.time() - t)
    t = time.time()
    r = sample((4.0, 0.3, 0, 20.0))
    print(cond(r, 0), cond(r, 0.4), time.time() - t)
