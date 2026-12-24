"""Independent check of patterns.csv. It shares no code with generate.py.

Bonds are found from atom positions in real space, and det A(k) is followed in the periodic gauge.
  1. gap: minimum of the smallest |eigenvalue| of the full Hamiltonian, compared with the table.
  2. gapless rows: a zero of det A(k) with non-zero winding number cannot be removed by rounding
     errors or by small changes of the hoppings, so it shows that the gap is exactly zero.
  3. gapped rows: 1/m <= 8/E_g + 3/2 (the theorem inverse_mass_le, t = 1).
  4. completeness for small cells: a brute-force list without any symmetry reduction gives the same
     set of (fraction removed, gap).
Usage: python3 verify.py [largest cell index for step 4, default 7]
"""
import csv
import itertools
import os
import sys
from collections import Counter
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from scipy.optimize import minimize

A1, A2 = np.array([1.5, 3**0.5 / 2]), np.array([1.5, -(3**0.5) / 2])


def build(a, b, d, mask):
    """Off-diagonal block as a list of (row, column, integer lattice shift)."""
    m = a * d
    cells = [(x, y) for y in range(d) for x in range(a)]
    pos_b = np.array([x * A1 + y * A2 for x, y in cells])
    pos_a = pos_b + [1.0, 0.0]
    rows = [i for i in range(m) if mask >> i & 1]
    cols = [i for i in range(m) if mask >> (m + i) & 1]
    s1, s2 = a * A1, b * A1 + d * A2
    bonds = []
    for (r, i), (c, j) in itertools.product(enumerate(rows), enumerate(cols)):
        base = pos_b[j] - pos_a[i]
        centre = np.round(np.linalg.solve(np.array([s1, s2]).T, -base)).astype(int)
        for n in itertools.product(range(-4, 5), repeat=2):
            shift = centre + n
            if abs(np.linalg.norm(base + shift[0] * s1 + shift[1] * s2) - 1) < 1e-9:
                bonds.append((r, c, tuple(int(v) for v in shift)))
    return len(rows), len(cols), bonds


def blocks(n, bonds, k):
    out = np.zeros((len(k), n, n), complex)
    for r, c, s in bonds:
        out[:, r, c] += np.exp(1j * (k @ s))
    return out


def level(n, bonds, k):
    """Smallest |E| of the full 2n x 2n Hamiltonian."""
    off = blocks(n, bonds, k)
    h = np.zeros((len(k), 2 * n, 2 * n), complex)
    h[:, :n, n:] = off
    h[:, n:, :n] = off.conj().transpose(0, 2, 1)
    return np.abs(np.linalg.eigvalsh(h)).min(axis=1)


def winding(values):
    return round(np.angle(np.roll(values, -1) * values.conj()).sum() / (2 * np.pi))


def analyse(n, bonds, grid=36):
    """(smallest gap found, True if a zero with non-zero winding exists)."""
    g = 2 * np.pi * (np.arange(grid) + 0.2360679) / grid
    k = np.stack(np.meshgrid(g, g, indexing="ij"), -1)
    e = np.linalg.svd(blocks(n, bonds, k.reshape(-1, 2)), compute_uv=False)[:, -1].reshape(grid, grid)
    det = np.linalg.det(blocks(n, bonds, k.reshape(-1, 2))).reshape(grid, grid)
    corners = [det, np.roll(det, -1, 0), np.roll(det, (-1, -1), (0, 1)), np.roll(det, -1, 1)]
    turn = sum(np.angle(corners[(i + 1) % 4] * corners[i].conj()) for i in range(4)) / (2 * np.pi)
    protected = bool((np.abs(turn) > 0.5).any())
    minima = np.all([e <= np.roll(e, s, (0, 1)) for s in itertools.product((-1, 0, 1), repeat=2)], 0)
    starts = sorted(np.argwhere(minima).tolist(), key=lambda q: e[tuple(q)])[:6]
    best = np.inf
    for q in starts:
        r = minimize(lambda x: level(n, bonds, x[None])[0], k[tuple(q)], method="Nelder-Mead",
                     options=dict(xatol=1e-9, fatol=1e-12))
        best = min(best, r.fun)
        if r.fun < 1e-6 and not protected:
            t = 2 * np.pi * np.arange(48) / 48
            ring = r.x + 1e-2 * np.stack([np.cos(t), np.sin(t)], 1)
            protected = winding(np.linalg.det(blocks(n, bonds, ring))) != 0
        if protected and best < 1e-6:
            break
    return 2 * best, protected


def check(row):
    n, n2, bonds = build(*(int(row[c]) for c in ("a", "b", "d", "mask")))
    assert n == n2
    return analyse(n, bonds)


def percolates(n, bonds):
    """Every atom has two bonds and the sheet is connected in two directions."""
    if min(Counter(r for r, _, _ in bonds).get(i, 0) for i in range(n)) < 2:
        return False
    if min(Counter(c for _, c, _ in bonds).get(i, 0) for i in range(n)) < 2:
        return False
    place, stack, loops = {(0, 0): (0, 0)}, [(0, 0)], []
    while stack:
        side, i = u = stack.pop()
        for r, c, s in bonds:
            if (r, c)[side] != i:
                continue
            sign = 1 - 2 * side
            v = (1 - side, (c, r)[side])
            p = (place[u][0] + sign * s[0], place[u][1] + sign * s[1])
            if v not in place:
                place[v] = p
                stack.append(v)
            else:
                loops.append((p[0] - place[v][0], p[1] - place[v][1]))
    return len(place) == 2 * n and np.linalg.matrix_rank(np.array(loops)) == 2


def brute(cell):
    a, b, d = cell
    m, found = a * d, set()
    for size in range(1, m + 1):
        for x in itertools.combinations(range(m), size):
            left = sum(1 << i for i in x)
            for y in itertools.combinations(range(m), size):
                n, _, bonds = build_fast(cell, left, y)
                if percolates(n, bonds):
                    found.add((round(1 - size / m, 6), round(max(analyse(n, bonds, 18)[0], 0), 3)))
    return found


FULL = {}


def build_fast(cell, left, right):
    """Restriction of the full sheet's bond list; the sheet itself is built geometrically."""
    m = cell[0] * cell[2]
    if cell not in FULL:
        FULL[cell] = build(*cell, (1 << 2 * m) - 1)[2]
    rows = {i: n for n, i in enumerate(i for i in range(m) if left >> i & 1)}
    cols = {j: n for n, j in enumerate(right)}
    return len(rows), len(cols), [(rows[r], cols[c], s) for r, c, s in FULL[cell] if r in rows and c in cols]


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    here = os.path.dirname(os.path.abspath(__file__))
    rows = list(csv.DictReader(open(os.path.join(here, "patterns.csv"))))
    cells = [(a, b, m // a) for m in range(1, top + 1) for a in range(1, m + 1) if m % a == 0 for b in range(a)]
    with Pool() as pool:
        slow = pool.map_async(brute, cells[::-1], chunksize=1)
        results = pool.map(check, rows, chunksize=8)
        found = set().union(*slow.get())
    bad, tally = [], Counter()
    for row, (gap, protected) in zip(rows, results):
        status, listed = row["status"], float(row["gap_over_t"])
        tally[status, "winding zero" if protected else "no winding zero", "gap<1e-6" if gap < 1e-6 else "gap>=1e-6"] += 1
        if status == "gapped":
            ok = not protected and abs(gap - listed) < 2e-3 and gap >= float(row["gap_lower_bound_over_t"]) - 1e-9
            mass = float(row["best_mass"])
            ok = ok and 1 / mass <= 8 / gap + 1.5
        else:
            ok = protected or gap <= listed + 1e-6
        if not ok:
            bad.append((row["a"], row["b"], row["d"], row["mask"], status, listed, gap, protected))
    for key, count in sorted(tally.items()):
        print(count, *key)
    print("disagreements:", len(bad), bad[:10])
    listed = {(round(int(r["removed"]) / int(r["cell_sites"]), 6), round(float(r["gap_over_t"]), 3))
              for r in rows if int(r["a"]) * int(r["d"]) <= top}

    def missing(p, q):
        return [x for x in p if not any(x[0] == y[0] and abs(x[1] - y[1]) < 5e-3 for y in q)]
    print(f"brute force up to index {top}: {len(found)} classes; not in table {missing(found, listed)};"
          f" only in table {missing(listed, found)}")
    if bad or missing(found, listed) or missing(listed, found):
        sys.exit(1)


if __name__ == "__main__":
    main()
