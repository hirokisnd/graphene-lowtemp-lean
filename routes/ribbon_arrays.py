"""What width and width spread does a ribbon array need? Smooth armchair ribbons, nearest-neighbour model, edge bonds +12 %."""

import numpy as np, json
from rough_strips import cond, KT, T0


def bands(N, nk=400):
    k = np.linspace(0, np.pi, nk)
    H = np.zeros((nk, 2 * N, 2 * N), complex)  # sites A_j,B_j ; dimer lines j
    for j in range(N):
        e = 1.12 if j in (0, N - 1) else 1.0
        # intra-dimer bond alternates between intra- and inter-cell; use a uniform gauge with half-cell shift
        H[:, 2 * j, 2 * j + 1] += -T0 * e * np.exp(1j * k / 3) * 1
        if j + 1 < N:
            H[:, 2 * j + 1, 2 * j + 2] += -T0 * np.exp(1j * k / 6)
            H[:, 2 * j + 3, 2 * j] += -T0 * np.exp(1j * k / 6)
    H = H + H.conj().transpose(0, 2, 1)
    return np.linalg.eigvalsh(H)


def gap(N):
    E = bands(N)
    return 2 * np.abs(E).min(), np.sort(np.abs(E).min(0))[::2]


a = 0.123
if __name__ == "__main__":
    G = {N: gap(N) for N in range(8, 60)}
    print("N width gap", [(N, round((N - 1) * a, 2), round(G[N][0], 2)) for N in range(9, 36)])

    def g(N, mu):
        return sum(1 / (1 + np.exp((e - mu) / KT)) + 1 / (1 + np.exp((e + mu) / KT)) for e in G[N][1])

    rng = np.random.default_rng(0)
    print("mean sd | share gap>0.4 | median on/off | array on/off")
    for m in (1.5, 2.0, 2.5, 3.0, 3.5):
        for sd in (0.1, 0.2, 0.4):
            n = np.clip(np.round(rng.normal(m, sd, 4000) / a).astype(int) + 1, 8, 59)
            u, c = np.unique(n, return_counts=True)
            on = {N: g(N, G[N][0] / 2 + 0.15) for N in u}
            of = {N: g(N, 0) for N in u}
            mon = {N: g(N, 0.5) for N in u}
            r = np.repeat([mon[N] / of[N] for N in u], c)
            w = c / c.sum()
            met = u % 3 == 2
            f = lambda s: sum(w[s] * [mon[N] for N in u[s]]) / sum(w[s] * [of[N] for N in u[s]])
            print(
                m,
                sd,
                "| %.2f" % w[[G[N][0] > 0.4 for N in u]].sum(),
                "| %.0e | all %.0e | without N=3p+2: %.0e" % (np.median(r), f(np.ones(len(u), bool)), f(~met)),
            )
