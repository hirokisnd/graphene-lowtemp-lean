"""On/off ratio of ribbons whose edges come from the trimming simulation (trim.c). 40 nm channel, 300 K."""

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np, subprocess, json, sys
from multiprocessing import Pool
from rough_strips import T0, cond
from scipy.spatial import cKDTree

E = np.concatenate([np.arange(0, 0.6, 0.02), np.arange(0.6, 1.31, 0.05)])
HERE = os.path.dirname(os.path.abspath(__file__))


def edge(s, depth, seed):
    """row heights of a 200 nm edge after removing `depth` nm, relative to the mean"""
    if s == 0:
        return np.arange(940) % 2 - 0.5
    o = subprocess.check_output(
        [os.path.join(HERE, "trim"), "940", str(s), "1", str(seed), "dump", str(depth / 0.123)], text=True
    ).split()
    h = np.array(o[3:], float)
    return h - round(h.mean() / 2) * 2 - 0.5


def ribbon(a):
    """a = (mean width nm, s, depth nm, seed, channel length nm)"""
    W, s, depth, seed, Lnm = a
    rng = np.random.default_rng(seed + 1000)
    n = int(Lnm / 0.852) * 4
    c0 = 2 * rng.integers(0, (940 - n) // 2 + 1)
    N = int(round(W / 0.123)) + 1 + int(rng.integers(-1, 2))  # mean width known to one row at best
    top = edge(s, depth, 2 * seed + 1)[c0 : c0 + n]
    bot = edge(s, depth, 2 * seed + 2)[c0 : c0 + n]
    pad = 14
    M = N + 2 * pad
    col = np.arange(n)
    # a dimer sits on row j, column i when i+j is even
    sites = []
    keep = []
    t = pad + N - 1 + np.round(top + 0.5)
    b = pad - np.round(bot + 0.5)
    for i in col:
        for j in range(M):
            if (i + j) % 2 == 0:
                for d in (0, 1):
                    sites.append((1.5 * i + d, j * np.sqrt(3) / 2, i // 2))
                    keep.append(b[i] <= j <= t[i])
    P = np.array(sites)
    keep = np.array(keep)
    cell = P[:, 2].astype(int)
    o = np.argsort(cell, kind="stable")
    P, keep, cell = P[o], keep[o], cell[o]
    nc = n // 2
    Mc = len(P) // nc
    pr = cKDTree(P[:, :2]).query_pairs(1.01, output_type="ndarray")
    while True:
        q = pr[keep[pr[:, 0]] & keep[pr[:, 1]]]
        deg = np.bincount(q.ravel(), minlength=len(P))
        bad = keep & (deg < 2) & (P[:, 0] > 2) & (P[:, 0] < 1.5 * n - 3)
        if not bad.any():
            break
        keep &= ~bad
    h = np.where((deg[q[:, 0]] == 2) & (deg[q[:, 1]] == 2), 1.12, 1.0) * T0
    H0 = np.zeros((nc, Mc, Mc))
    H1 = np.zeros((nc, Mc, Mc))
    for (i, j), v in zip(q, h):
        if cell[i] > cell[j]:
            i, j = j, i
        x, y = i % Mc, j % Mc
        if cell[i] == cell[j]:
            H0[cell[i], x, y] = H0[cell[i], y, x] = -v
        else:
            H1[cell[i], x, y] = -v
    k = keep.reshape(nc, Mc)
    use = np.where(k.any(0))[0]
    H0 += np.einsum("ci,ij->cij", np.where(k, 0, 1e4), np.eye(Mc))
    H0 = H0[:, use][:, :, use]
    H1 = H1[:, use][:, :, use]
    m = len(use)
    S = np.diag(np.full(m, -0.5j * T0))
    T = []
    for e in E:
        z = (e + 1e-6j) * np.eye(m)
        g = np.linalg.inv(z - H0[0] - S)
        F = g
        for c in range(1, nc):
            V = H1[c - 1]
            g = np.linalg.inv(z - H0[c] - V.T @ g @ V - (S if c == nc - 1 else 0))
            F = F @ V @ g
        T.append(float(T0**2 * (abs(F) ** 2).sum()))
    return dict(W=W, L=Lnm, s=s, depth=depth, seed=seed, N=N, E=E.tolist(), T=T)


def summary(R):
    print("width channel s depth | median on/off (p10, p90) | on conductance 2e2/h | array on/off")
    for key in dict.fromkeys((x["W"], x["L"], x["s"], x["depth"]) for x in R):
        r = [x for x in R if (x["W"], x["L"], x["s"], x["depth"]) == key]
        on = np.array([cond(x, 0.5) for x in r])
        A = np.array([[cond(x, m) for m in np.arange(0, 0.21, 0.05)] for x in r])
        q = np.percentile(on / A.min(1), [50, 10, 90])
        print(
            "%g %g %.0e %g" % key, "| %.0e (%.0e, %.0e) | %.3f | %.0e" % (*q, np.median(on), on.sum() / A.sum(0).min())
        )


if __name__ == "__main__":
    J = [
        (W, s, d, k, 40)
        for W in (2.0, 3.0)
        for s, d in ((0, 0), (1e6, 1.0), (1e4, 1.0), (1e3, 1.0), (1e2, 1.0), (1, 1.0), (1e4, 2.0), (1e3, 2.0), (1, 2.0))
        for k in range(24)
    ]
    J += [(2.0, s, 1.5, k, 200) for s in (1e5, 1e4, 1e3, 1.0) for k in range(16)]
    if len(sys.argv) > 1:
        J = [j for j in J if j[4] == int(sys.argv[1])]
    with Pool(4) as p:
        R = p.map(ribbon, sorted(J, key=lambda j: -j[4]), chunksize=1)
    json.dump(R, open(f'trimmed{sys.argv[1] if len(sys.argv)>1 else ""}.json', "w"))
    summary(R)
