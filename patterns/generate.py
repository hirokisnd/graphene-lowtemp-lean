"""Exhaustive list of periodic hole patterns in graphene, nearest-neighbour model, t = 1.

Covers every superlattice of index m = a*d <= M and every way to remove equally many atoms from both
sublattices, each counted once up to translations, rotations and reflections. Kept if every remaining
atom has at least two bonds, the sheet is connected in two directions, and (a,0), (b,d) is its true
period. Usage: python3 generate.py [M, default 12]   (writes patterns.csv; about a minute for 12)
"""
import csv
import itertools
import math
import os
import sys
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from scipy.optimize import minimize

# Atom A of cell r is bonded to atom B of cells r + (1,0), r + (0,1) and r.
SHIFTS = [(1, 0), (0, 1), (0, 0)]
A1, A2 = np.array([1.5, 3**0.5 / 2]), np.array([1.5, -(3**0.5) / 2])  # bond length 1
BONDS = [A1 - [1.0, 0.0], A2 - [1.0, 0.0], np.array([-1.0, 0.0])]
SHORT = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]  # shortest lattice vectors, in order
POINT_GROUP = [(SHORT[i], SHORT[(i + s) % 6]) for i in range(6) for s in (1, -1)]

HOPPING_EV = 2.7
MASS_UNIT = 7.62 / 1.42**2 / HOPPING_EV  # hbar^2 / (m0 t a^2), with a = 1.42 angstrom


def reduce_cell(lattice, r):
    a, b, d = lattice
    q = r[1] // d
    return (r[0] - q * b) % a, r[1] - q * d


def canonical_lattice(v, w):
    (x1, y1), (x2, y2) = v, w
    while y1:
        q = y2 // y1
        x1, y1, x2, y2 = x2 - q * x1, y2 - q * y1, x1, y1
    if y2 < 0:
        x2, y2 = -x2, -y2
    a = abs(x1)
    return a, x2 % a, y2


def transform(g, p):
    return g[0][0] * p[0] + g[1][0] * p[1], g[0][1] * p[0] + g[1][1] * p[1]


def images(lattice):
    a, b, d = lattice
    return {canonical_lattice(transform(g, (a, 0)), transform(g, (b, d))) for g in POINT_GROUP}


def to_thirds(site):
    (x, y), kind = site
    return 3 * x + (kind == 0), 3 * y + (kind == 0)


def from_thirds(p):
    if p[0] % 3 == 0 and p[1] % 3 == 0:
        return (p[0] // 3, p[1] // 3), 1
    if p[0] % 3 == 1 and p[1] % 3 == 1:
        return (p[0] // 3, p[1] // 3), 0
    return None


class Sheet:
    """The sheet without holes on the torus given by `lattice`: bonds and symmetries."""

    def __init__(self, lattice):
        a, b, d = self.lattice = lattice
        self.m = m = a * d
        cells = [(x, y) for y in range(d) for x in range(a)]
        number = {c: i for i, c in enumerate(cells)}
        self.neighbours = [[0] * 3 for _ in range(2 * m)]
        self.bonds = []  # (A atom, B atom, direction, displacement of the image cell)
        for i, c in enumerate(cells):
            for k, s in enumerate(SHIFTS):
                r = c[0] + s[0], c[1] + s[1]
                home = reduce_cell(lattice, r)
                j = number[home]
                self.neighbours[i][k], self.neighbours[m + j][k] = m + j, i
                self.bonds.append((i, j, k, (r[0] - home[0], r[1] - home[1])))
        sites = [(c, kind) for kind in (0, 1) for c in cells]

        def index(site):
            return number[reduce_cell(lattice, site[0])] + m * site[1]

        self.translations = [[index(((c[0] + s[0], c[1] + s[1]), kind)) for c, kind in sites] for s in cells[1:]]
        symmetries = set()
        for g in POINT_GROUP:
            if canonical_lattice(transform(g, (a, 0)), transform(g, (b, d))) != lattice:
                continue
            for offset, s in itertools.product((0, 1), cells):
                moved = [transform(g, to_thirds(site)) for site in sites]
                moved = [from_thirds((x + offset + 3 * s[0], y + offset + 3 * s[1])) for x, y in moved]
                if None not in moved:
                    symmetries.add(tuple(index(site) for site in moved))
        self.symmetries = sorted(symmetries)

    def candidate_masks(self):
        m = self.m
        masks = np.arange(1, 1 << 2 * m, dtype=np.int64)
        masks = masks[np.bitwise_count(masks & ((1 << m) - 1)) == np.bitwise_count(masks >> m)]
        ok = np.ones(len(masks), bool)
        for i in range(2 * m):
            degree = sum((masks >> j) & 1 for j in self.neighbours[i])
            ok &= ((masks >> i) & 1 == 0) | (degree >= 2)
        masks = masks[ok]
        for p in self.symmetries:
            masks = masks[permute(masks, p) >= masks]
        for p in self.translations:
            masks = masks[permute(masks, p) != masks]
        return masks.tolist()


def permute(masks, p):
    out = np.zeros_like(masks)
    for i, j in enumerate(p):
        out |= ((masks >> i) & 1) << j
    return out


def connected_in_two_directions(atoms, bonds):
    links = {}
    for i, j, _, (x, y) in bonds:
        links.setdefault((0, i), []).append(((1, j), (x, y)))
        links.setdefault((1, j), []).append(((0, i), (-x, -y)))
    start = next(iter(links))
    place, stack, loops = {start: (0, 0)}, [start], set()
    while stack:
        u = stack.pop()
        for v, w in links[u]:
            p = place[u][0] + w[0], place[u][1] + w[1]
            if v not in place:
                place[v] = p
                stack.append(v)
            elif place[v] != p:
                loops.add((p[0] - place[v][0], p[1] - place[v][1]))
    return len(place) == atoms and any(x[0] * y[1] != x[1] * y[0] for x in loops for y in loops)


def singular_values(n, hops, k):
    """Non-negative energies at the momenta `k`, smallest first."""
    block = np.zeros((len(k), n, n), complex)
    for i, j, direction in hops:
        block[:, i, j] += np.exp(1j * (k @ BONDS[direction]))
    return np.linalg.svd(block, compute_uv=False)[:, ::-1]


def band_edge(n, hops, reciprocal, tol=0.01):
    """Upper and lower bound for the lowest non-negative energy over all momenta.

    Squares are discarded once |energy(k) - energy(k')| <= 3 |k - k'| shows that they cannot matter.
    """
    size = 8
    ticks = (np.arange(size) + 0.5) / size
    centres = np.stack(np.meshgrid(ticks, ticks, indexing="ij"), -1).reshape(-1, 2)
    half, best, floor = 0.5 / size, np.inf, np.inf
    diagonal = np.linalg.norm(np.array([[1, 1], [1, -1]]) @ reciprocal, axis=1).max()
    for _ in range(14):
        energy = singular_values(n, hops, centres @ reciprocal)[:, 0]
        best = min(best, energy.min())
        if best < 2e-3:
            return best, 0.0
        lower = energy - 3 * half * diagonal
        keep = lower < best - tol
        floor = min(floor, lower[~keep].min(initial=np.inf))
        if not keep.any():
            return best, max(0.0, min(floor, best))
        rest, centres = lower[keep].min(), centres[keep]
        if len(centres) > 60000:
            break
        half /= 2
        centres = np.concatenate([centres + half * np.array(s) for s in itertools.product((1, -1), repeat=2)])
    return best, max(0.0, min(floor, rest))


def masses(n, hops, reciprocal, step=0.01):
    """Refined band edge, then the largest and smallest effective mass (units hbar^2 / (t a^2))."""
    ticks = np.arange(24) / 24
    grid = np.stack(np.meshgrid(ticks, ticks), -1).reshape(-1, 2) @ reciprocal

    def edge(k):
        return singular_values(n, hops, k)[:, 0]

    fits = [minimize(lambda k: edge(k[None])[0], grid[q], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-13))
            for q in np.argsort(edge(grid))[:3]]
    fit = min(fits, key=lambda f: f.fun)
    angle = np.arange(12) * np.pi / 12
    u = step * np.stack([np.cos(angle), np.sin(angle)], 1)
    curvature = (edge(fit.x + u) + edge(fit.x - u) - 2 * fit.fun) / step**2
    return fit.fun, 1 / max(curvature.min(), 1e-6), 1 / curvature.max()


def run(lattice):
    sheet = Sheet(lattice)
    m, (a, b, d) = sheet.m, lattice
    reciprocal = 2 * np.pi * np.linalg.inv(np.array([a * A1, b * A1 + d * A2])).T
    rows = []
    for mask in sheet.candidate_masks():
        left = {i: n for n, i in enumerate(i for i in range(m) if mask >> i & 1)}
        right = {j: n for n, j in enumerate(j for j in range(m) if mask >> (m + j) & 1)}
        n = len(left)
        bonds = [x for x in sheet.bonds if x[0] in left and x[1] in right]
        if not connected_in_two_directions(2 * n, bonds):
            continue
        hops = [(left[i], right[j], k) for i, j, k, _ in bonds]
        upper, lower = band_edge(n, hops, reciprocal)
        status = "gapped" if lower > 0 else "gapless" if 2 * upper < 0.004 else "undecided"
        extra = [""] * 4
        if status == "gapped":
            upper, worst, light = masses(n, hops, reciprocal)
            extra = [f"{x:.4f}" for x in (worst, light, worst * MASS_UNIT, light * MASS_UNIT)]
        rows.append([a, b, d, mask, 2 * m, 2 * (m - n), status, f"{2 * upper:.5f}",
                     f"{math.floor(2e5 * lower) / 1e5:.5f}", f"{2 * upper * HOPPING_EV:.3f}", *extra])
    return rows


HEADER = ("a b d mask cell_sites removed status gap_over_t gap_lower_bound_over_t gap_eV "
          "worst_mass best_mass worst_mass_over_m0 best_mass_over_m0").split()


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    lattices = sorted({min(images((a, b, m // a))) for m in range(1, top + 1)
                       for a in range(1, m + 1) if m % a == 0 for b in range(a)},
                      key=lambda x: -x[0] * x[2])
    with Pool() as pool:
        rows = [row for part in pool.map(run, lattices, chunksize=1) for row in part]
    rows.sort(key=lambda r: (r[4], r[:4]))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "patterns.csv"), "w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(HEADER)
        writer.writerows(rows)
    print(len(rows), {s: sum(r[6] == s for r in rows) for s in ("gapped", "gapless", "undecided")})


if __name__ == "__main__":
    main()
