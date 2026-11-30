"""Numerical statements of the third paper (EMPIRICAL; floating point).

Greedy energy sequences on the circle with the Bernoulli kernel B2(u) = {u}^2 - {u} + 1/6
(Brown-Steinerberger), started from several initial sets. With Q = -pot/2 =
sum_k psi({t - x_k}) - n/12, Q is concave between points with upward kinks at the points, so
max Q is attained at a gap vertex t_c = (c + sum_k y_k)/n - 1/2 (mod 1) and min Q at a point;
both are evaluated exactly (in floating point). Reports, over n in [2m, NMAX] (every n < 2000, then every 97th n and n = NMAX):
  max_n sup_t |pot_n(t)|   (Theorem: <= 1 + m/2),
  max_n D_n / log n        (D_n = extreme discrepancy over arcs, unnormalised).
Usage: python3 experiments/paper3_numerics.py NMAX
"""
import math
import sys

import numpy as np


def Qvals(y, t):
    n = len(y)
    s = np.mod(t[:, None] - y[None, :], 1.0) if len(t) * n < 4e7 else None
    if s is not None:
        return (s * (1 - s) / 2).sum(axis=1) - n / 12
    out = np.empty(len(t))
    for i in range(0, len(t), 2000):
        out[i:i + 2000] = Qvals(y, t[i:i + 2000])
    return out


def run(start, nmax, tie_rng=None):
    pts = list(np.mod(start, 1.0))
    m = len(pts)
    worst_pot, worst_ratio, late = 0.0, (0.0, 0), (0.0, 0)
    y = np.sort(np.array(pts))
    while len(pts) < nmax:
        n = len(y)
        c = np.arange(n + 1)
        cand = np.mod((c + y.sum()) / n - 0.5, 1.0)
        # Q at candidates via prefix sums: psi({t-y}) summed
        cs, cs2 = np.concatenate([[0], np.cumsum(y)]), np.concatenate([[0], np.cumsum(y * y)])
        k = np.searchsorted(y, cand, side="right")
        S1 = k * cand - cs[k] + (n - k) * (cand + 1) - (cs[n] - cs[k])
        S2 = (k * cand ** 2 - 2 * cand * cs[k] + cs2[k]) + ((n - k) * (cand + 1) ** 2
              - 2 * (cand + 1) * (cs[n] - cs[k]) + (cs2[n] - cs2[k]))
        v = (S1 - S2) / 2 - n / 12
        best = np.flatnonzero(v >= v.max() - 1e-12)
        x = cand[best[0] if tie_rng is None else tie_rng.choice(best)]
        pts.append(x)
        y = np.insert(y, np.searchsorted(y, x), x)
        n += 1
        if n >= 2 * m and (n < 2000 or n % 97 == 0 or n == nmax):
            # exact max/min of Q_n: max at vertices, min at points
            cand2 = np.concatenate([np.mod((np.arange(n + 1) + y.sum()) / n - 0.5, 1.0), y])
            q = Qvals(y, cand2)
            worst_pot = max(worst_pot, 2 * max(q.max(), -q.min()))
            i = np.arange(1, n + 1)
            D = (i - n * y).max() - (i - 1 - n * y).min()
            if n >= 16 and D / math.log(n) > worst_ratio[0]:
                worst_ratio = (D / math.log(n), n)
            if n >= 1000 and D / math.log(n) > late[0]:
                late = (D / math.log(n), n)
    return worst_pot, worst_ratio, late


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    rng = np.random.default_rng(3)
    cases = [("{0} (any first point)", [0.0]), ("{0.3, 0.8} (B-S, Sec. 1.1)", [0.3, 0.8]),
             ("{1/3, 4/5} (B-S, Fig. 3)", [1 / 3, 4 / 5]), ("10 random", list(rng.random(10))),
             ("20 clustered in [0,0.02)", [0.001 * i for i in range(20)])]
    for name, st in cases:
        wp, (r, nr), (r2, n2) = run(st, nmax)
        print(f"{name:28s} m={len(st):2d}: max sup|pot| = {wp:.4f} (bound {1 + len(st) / 2:.1f});"
              f" max D_n/log n = {r:.3f} (n = {nr}); over n >= 1000: {r2:.3f} (n = {n2})", flush=True)
