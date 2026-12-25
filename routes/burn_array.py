"""Burn-in of random ribbon arrays: which gaps burn, which survive, and what on/off ratio is left."""

import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from burn_physics import *
from multiprocessing import Pool

KB = 8.617e-5
DEFAULT = dict(
    Rc_ox=3e-8, imax=6e-6, mfp=20.0
)  # oxide boundary resistance (m2K/W), saturation current of a ribbon (A), mean free path (nm)
EG = np.array([0.03, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.5, 0.6, 0.8, 1.0, 1.3, 1.8])
VD = np.array([0.25, 0.5, 0.75, 1.0, 1.3, 1.6, 2.0, 2.5, 3.0, 4.0, 5.5, 7.0])
RV = np.array([-0.5, 0, 0.25, 0.5, 0.75, 1.0, 1.5])


def tab(a):
    L, tox, phi = a
    P = potential(L, tox)
    return np.array([[[current([e, 2 * e], P, r * -v, -v, phi=phi) for r in RV] for v in VD] for e in EG])


def width_gap(w, scen):
    """gap (eV) of a w-nm armchair ribbon, class c=0,1,2 for N=3p,3p+1,3p+2: LDA or GW fits of Yang et al. 2007, or their mean"""
    N = np.maximum(np.round(w / 0.123).astype(int) + 1, 6)
    c = N % 3
    A = (N - 1) * 1.23 + 2.4
    lda = np.choose(c, [7.6 / (A - 1.7), 15.8 / (A + 0.1), 3.0 / (A - 0.4)])
    gw = np.choose(c, [31.3 / (A + 2.9), 44.4 / (A + 1.8), 14.6 / (A + 1.3)])
    return dict(lda=lda, gw=gw, mean=(lda + gw) / 2)[scen]


def burn(eg, L, tox, T, iv, rng, Vmax, par=DEFAULT):
    """ramp the drain voltage; True where a ribbon passes 600 C"""
    n = len(eg)
    sp = rng.normal(size=(4, n))
    r = dT_per_W(L, 2.0, tox, Rc=par["Rc_ox"]) * np.exp(0.25 * sp[0])
    rc = 6e3 * np.exp(0.5 * sp[1])
    mfp = par["mfp"] * np.exp(0.4 * sp[2])
    im = par["imax"] * np.exp(0.2 * sp[3])
    dead = np.zeros(n, bool)
    le = np.log(EG)
    Tm = np.full(n, 300.0)
    out = []
    for v in np.arange(0.25, Vmax + 0.01, 0.05):
        j = np.interp(v, VD, np.arange(len(VD)))
        j0 = min(int(j), len(VD) - 2)
        f = j - j0
        col = (1 - f) * np.log(T[:, j0, iv] + 1e-30) + f * np.log(T[:, j0 + 1, iv] + 1e-30)
        leak = np.exp(np.interp(np.log(np.clip(eg, EG[0], EG[-1])), le, col))
        Rser = rc + (1 + L / mfp) / G0
        t = np.full(n, 300.0)
        for _ in range(60):  # heating raises the thermal carrier density
            cond = 1 / Rser * np.minimum(1, 2 * np.exp(-eg / 2 / KB / t))
            i = np.minimum(leak, v / Rser) + cond * v
            i = np.minimum(i, v / Rser)
            i = i / np.sqrt(1 + (i / im) ** 2)
            t = np.minimum(0.5 * t + 0.5 * (300 + r * v * i), 2000)
        dead |= t > 873
        Tm = np.maximum(Tm, t)
        out.append((v, dead.copy()))
    return out


def onoff(eg):
    return 1 / np.maximum(2 * np.exp(-eg / 2 / 0.0259), 1e-6)


TARGET = 1e4


def case(a):
    w, s, scen, tox, TT, par = a
    lengths = sorted({k[0] for k in TT})
    eg = width_gap(np.random.default_rng(1).normal(w, s, 3000), scen)
    o = onoff(eg)
    sm = eg < 0.25
    rows = []
    for L in lengths:
        for iv, rv in enumerate(RV):
            r1, r2 = [burn(eg, L, tox, TT[L, tox, p], iv, np.random.default_rng(2), 7.0, par) for p in (0.1, 0.3)]
            for (v, d1), (_, d2) in zip(r1, r2):
                q = [
                    (
                        1 / np.mean(1 / o[~d]) if (~d).sum() > 20 else 0,
                        (~d).mean(),
                        d[sm].mean() if sm.any() else np.nan,
                        d[~sm].mean(),
                    )
                    for d in (d1, d2)
                ]
                rows.append((L, rv, v, min(x[0] for x in q), min(x[1] for x in q), q))
    ok = [r for r in rows if r[3] >= TARGET]
    b = max(ok, key=lambda r: r[4]) if ok else None
    win = sorted(r[2] for r in ok if b and r[0] == b[0] and r[1] == b[1] and r[4] >= b[4] - 0.1)
    return dict(
        w=w,
        scen=scen,
        tox=tox,
        small=float(sm.mean()),
        before=float(1 / np.mean(1 / o)),
        best=(
            None
            if b is None
            else dict(
                L=b[0],
                vg_over_vd=-float(b[1]) if b[1] else 0.0,
                V=float(b[2]),
                onoff=float(b[3]),
                kept=float(b[4]),
                window=[float(win[0]), float(win[-1])],
                small_burnt=[float(x[2]) for x in b[5]],
                others_lost=[float(x[3]) for x in b[5]],
            )
        ),
    )


VARIANTS = {
    "default": {},
    "boundary resistance 1e-8": dict(Rc_ox=1e-8),
    "boundary resistance 5e-8": dict(Rc_ox=5e-8),
    "saturation current x2": dict(imax=12e-6),
    "mean free path 50 nm": dict(mfp=50.0),
}


def line(r):
    b = r["best"]
    print(
        r["w"],
        r["scen"],
        "oxide",
        r["tox"],
        r.get("variant", ""),
        "small %.2f before %.0e" % (r["small"], r["before"]),
        (
            "| none"
            if b is None
            else "| L %g Vg/|Vd| %g V %.1f-%.1f on/off %.0e kept %.2f small burnt %.2f"
            % (b["L"], b["vg_over_vd"], *b["window"], b["onoff"], b["kept"], min(b["small_burnt"]))
        ),
        flush=True,
    )


if __name__ == "__main__":
    import json

    geos = [(L, x, p) for L in (30, 50, 70, 100, 200, 400) for x in (15, 90, 300) for p in (0.1, 0.3)]
    with Pool(4) as pl:
        TT = dict(zip(geos, pl.map(tab, geos, chunksize=1)))
        sub = {x: {k: v for k, v in TT.items() if k[1] == x and k[0] >= 100} for x in (15, 90, 300)}
        J = [
            (w, s, c, x, "default")
            for w, s in ((2.0, 0.2), (3.5, 0.4))
            for c in ("lda", "mean", "gw")
            for x in (15, 90, 300)
        ]
        J += [(2.0, 0.2, c, x, v) for v in VARIANTS if v != "default" for c in ("lda", "mean") for x in (90, 300)]
        R = pl.map(case, [(w, s, c, x, sub[x], {**DEFAULT, **VARIANTS[v]}) for w, s, c, x, v in J], chunksize=1)
    short = [
        (w, sd, c, x, L)
        for w, sd, LL in ((2.0, 0.2, (30, 50, 70, 100)), (3.5, 0.4, (50,)))
        for L in LL
        for c in ("lda", "mean", "gw")
        for x in (15, 90, 300)
    ]
    with Pool(4) as pl:
        R += pl.map(
            case,
            [(w, s, c, x, {(L, x, p): TT[L, x, p] for p in (0.1, 0.3)}, DEFAULT) for w, s, c, x, L in short],
            chunksize=1,
        )
    J += [(*j[:4], f"channel {j[4]} nm") for j in short]
    for r, j in zip(R, J):
        r["variant"] = j[4]
        line(r)
    json.dump(R, open("burn_results.json", "w"), indent=1)
