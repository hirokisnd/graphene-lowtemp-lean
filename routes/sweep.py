"""Sweep of strip width and edge roughness; writes sweep.json. About 9 minutes on 4 cores."""

from rough_strips import *

J = [
    (W, s, k, 20.0)
    for W in (7.0, 5.0, 4.0, 3.0, 2.0)
    for s in (0, 0.15, 0.3, 0.6)
    for k in range(16)
    if s < W / 4 + 0.11
]
if __name__ == "__main__":
    with Pool(4) as p:
        R = p.map(sample, J, chunksize=1)
    json.dump(R, open("sweep.json", "w"))
    print("W sig | median onoff, p10, p90 | median Gon(2e2/h) | array on/off (mean/mean)")
    for W in (2.0, 3.0, 4.0, 5.0, 7.0):
        for s in (0, 0.15, 0.3, 0.6):
            r = [x for x in R if x["W"] == W and x["sig"] == s]
            if not r:
                continue
            on = np.array([cond(x, 0.5) for x in r])
            off = np.array([cond(x, 0) for x in r])
            q = np.percentile(on / off, [50, 10, 90])
            print(W, s, "| %.1e %.1e %.1e | %.3f | %.1e" % (*q, np.median(on), on.mean() / off.mean()))
