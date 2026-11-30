"""Continuum search and diagnostics for the shifted Bernoulli rule (NumPy)."""

import argparse
import csv
import sys

import numpy as np


DIAGONAL = 5 / 36


def factor(u):
    return (np.remainder(u, 1.0) - 0.5) ** 2 + 0.25


def potential(queries, points):
    result = np.empty(len(queries))
    for first in range(0, len(queries), 128):
        batch = queries[first:first + 128]
        # Both inputs are in [0, 1]. Evenness makes abs sufficient here.
        x = np.abs(batch[:, 0, None] - points[None, :, 0]) - 0.5
        y = np.abs(batch[:, 1, None] - points[None, :, 1]) - 0.5
        result[first:first + len(batch)] = ((x * x + 0.25) * (y * y + 0.25)).sum(axis=1)
        result[first:first + len(batch)] -= len(points) / 9
    return result


def refine_in_cell(z, points):
    """Newton steps inside one smooth convex cell, for better upper bounds."""
    offset = np.remainder(z - points, 1.0)
    lo, hi = -offset.min(axis=0), (1 - offset).min(axis=0)
    t = np.zeros(2)
    for _ in range(8):
        u, v = (offset + t - 0.5).T
        f, g = u * u + 0.25, v * v + 0.25
        gradient = 2 * np.array([u @ g, v @ f])
        cross = 4 * (u @ v)
        hessian = np.array([[2 * g.sum(), cross], [cross, 2 * f.sum()]])
        if np.linalg.norm(gradient, ord=np.inf) < 1e-12:
            break
        try:
            step = np.linalg.solve(hessian, gradient)
        except np.linalg.LinAlgError:
            break
        nxt = t - step
        if np.any(nxt <= lo) or np.any(nxt >= hi):
            break
        t = nxt
    return np.remainder(z + t, 1.0)


def minimize(mesh, points, gap):
    """Return a point and a global gap bound for exact evaluations in this search."""
    size = len(mesh)
    ix, iy = np.unravel_index(mesh.argmin(), mesh.shape)
    best = np.array([ix, iy], dtype=float) / size
    value = mesh[ix, iy]
    candidate = refine_in_cell(best, points)
    improved = potential(candidate[None, :], points)[0]
    if improved < value:
        best, value = candidate, improved

    corners = np.stack([mesh, np.roll(mesh, -1, axis=0),
                        np.roll(mesh, -1, axis=1),
                        np.roll(mesh, (-1, -1), axis=(0, 1))], axis=-1)
    # P at any point in a square is at least its bilinear interpolant minus
    # n * side**2 / 4, by the separate upper second derivative bounds n.
    indices = np.indices(mesh.shape).reshape(2, -1).T
    lower = indices / size
    corners = corners.reshape(-1, 4)
    side = 1 / size
    offsets = np.array([[0, 1], [1, 0], [1, 1], [1, 2], [2, 1]])
    for _ in range(24):
        keep = corners.min(axis=1) - len(points) * side**2 / 4 < value - gap
        if not keep.any():
            return best, value
        lower, corners = lower[keep], corners[keep]
        side /= 2
        queries = lower[:, None, :] + side * offsets
        flat = queries.reshape(-1, 2)
        new = potential(flat, points).reshape(-1, 5)
        row, col = np.unravel_index(new.argmin(), new.shape)
        if new[row, col] < value:
            best, value = queries[row, col] % 1, new[row, col]
            candidate = refine_in_cell(best, points)
            improved = potential(candidate[None, :], points)[0]
            if improved < value:
                best, value = candidate, improved
        a, b, c, d = corners.T
        l, u, mid, v, r = new.T
        corners = np.concatenate([np.column_stack(q) for q in
                                  ((a, u, l, mid), (u, b, mid, r),
                                   (l, mid, c, v), (mid, r, v, d))])
        lower = np.concatenate([lower + side * q for q in
                                np.array([[0, 0], [1, 0], [0, 1], [1, 1]])])
    raise RuntimeError("Search did not reach the requested global tolerance")


def marginal_minimum(coordinates):
    x = np.sort(coordinates)
    total = x.sum()
    n = len(x)
    cuts = np.arange(1, n + 1)
    first_moment = total - (n - cuts)
    second_moment = (x @ x) + (n - cuts) - 2 * (total - np.cumsum(x))
    midpoint = np.clip(first_moment / n + 0.5, x, np.r_[x[1:], x[0] + 1])
    t = midpoint - 0.5
    return (n * t * t - 2 * t * first_moment + second_moment - n / 12).min()


def bernoulli6(t):
    t = t % 1
    return t**2 * (t**2 * (t**2 - 3 * t + 2.5) - 0.5) + 1 / 42


def smoothed_factor(t, h):
    centered = sum(w * bernoulli6(t + j * h)
                   for j, w in zip(range(-2, 3), (1, -4, 6, -4, 1)))
    return 1 / 3 + centered / (360 * h**4)


def star_error(points):
    """Unnormalized star discrepancy, computed at breakpoints and limits."""
    x, xi = np.unique(points[:, 0], return_inverse=True)
    y, yi = np.unique(points[:, 1], return_inverse=True)
    counts = np.zeros((len(x), len(y)), dtype=int)
    np.add.at(counts, (xi, yi), 1)
    prefix = np.pad(counts.cumsum(axis=0).cumsum(axis=1), ((1, 0), (1, 0)))
    a, b = np.r_[0, x, 1], np.r_[0, y, 1]
    expected = len(points) * a[:, None] * b[None, :]
    at = prefix[np.ix_(x.searchsorted(a), y.searchsorted(b))]
    after = prefix[np.ix_(x.searchsorted(a, side="right"),
                         y.searchsorted(b, side="right"))]
    return max((after - expected).max(), (expected - at).max())


def diagnostics(points, m, p, probes):
    n = len(points)
    differences = points[:, None, :] - points[None, :, :]
    factors = factor(differences)
    energy = factors.prod(axis=2).sum() - n**2 / 9
    marginal_energy = max(factors.sum(axis=(0, 1)) - n**2 / 3)
    # Every separately convex cell has a maximum at one of its corners.
    maximum = (factors[:, :, 0] @ factors[:, :, 1].T).max() - n / 9
    residual_energy_ratio = []
    smooth_energy_ratio = []
    for h in (0.125, 0.25, 0.5):
        filtered = smoothed_factor(differences, h).prod(axis=2).sum() - n**2 / 9
        delta = 0.25 - smoothed_factor(0, h)**2
        residual_energy_ratio.append((energy - filtered) / ((m**2 + n - m) * delta))
        smooth_energy_ratio.append(filtered / ((3 + h**-3)**2 * p**2))

    regular = np.repeat((np.arange(probes) / probes)[:, None], 2, axis=1)
    point_indices = np.arange(0, n, max(1, n // (probes // 2)))
    sites = np.concatenate((regular, points[point_indices]))
    displacement = np.abs((sites[:, None, :] - points[None, :, :] + 0.5) % 1 - 0.5)
    scales = [2.0**-j for j in range(1, max(n, probes).bit_length() + 1)]
    tents = [np.maximum(1 - displacement / h, 0) - h for h in scales]
    factors_at_sites = factor(displacement)
    slice_score = max((t[:, :, i] @ factors_at_sites[:, :, 1 - i].T).max()
                      for t in tents for i in (0, 1))
    mixed_plus = mixed_minus = 0.0
    for t in tents:
        for u in tents:
            mixed = t[:, :, 0] @ u[:, :, 1].T
            mixed_plus = max(mixed_plus, mixed.max())
            mixed_minus = max(mixed_minus, -mixed.min())
    pair_distance = np.abs((differences + 0.5) % 1 - 0.5)
    marginal_tent_max = max((np.maximum(1 - pair_distance / h, 0).sum(axis=1)
                             - n * h).max() for h in scales)
    arcs = []
    for x in points.T:
        x = np.sort(x)
        slope_after = np.arange(1, n + 1) - n * x
        slope_before = slope_after - 1
        arcs.append(slope_after.max() - slope_before.min())
    return dict(energy=energy, oscillation=maximum + p,
                marginal_energy_max=marginal_energy, arc_error_max=max(arcs),
                star_error=star_error(points), marginal_tent_max=marginal_tent_max,
                slice_max=slice_score, mixed_plus=mixed_plus, mixed_minus=mixed_minus,
                residual_ratio_max=max(residual_energy_ratio),
                smooth_energy_ratio_max=max(smooth_energy_ratio))


def seed_points(name):
    if name == "origin":
        return np.zeros((1, 2))
    if name == "random5":
        return np.random.default_rng(2718).random((5, 2))
    if name == "cluster5":
        return (np.array([[0, 0], [2, 1], [3, 5], [6, 2], [8, 7]])
                + [31, 45]) / 512
    if name == "paired5":
        return np.array([[1, 1], [1, 9], [4, 8], [9, 8], [15, 13]]) / 16
    return np.array([[0, 0], [1, 0], [5, 4]]) / 8


def run(name, nmax, size, gap, probes):
    seed = seed_points(name)
    m = len(seed)
    values = np.zeros((size, size))
    points = np.empty((nmax, 2))
    coordinates = np.arange(size) / size
    ratio_min, marginal_penalty_max = np.inf, 0.0
    p_sum = 0.0
    checkpoints = {m, m + 1, 16, 32, 64, 127, 128, 256, 511, 512, 1024, nmax}
    for j in range(nmax):
        if j < m:
            new = seed[j]
        else:
            new, pmin = minimize(values, points[:j], gap)
            p_sum -= pmin
            d = np.abs((new - points[:j] + 0.5) % 1 - 0.5)
            weights = factor(d)
            for i in (0, 1):
                w = weights[:, 1 - i]
                ratio_min = min(ratio_min, (2 * w.sum() * d[:, i] / w).min())
                marginal_penalty_max = max(marginal_penalty_max, (
                    weights[:, i].sum() - j / 3 - marginal_minimum(points[:j, i])))
        points[j] = new
        values += (factor(coordinates - new[0])[:, None]
                   * factor(coordinates - new[1])[None, :] - 1 / 9)
        n = j + 1
        if n in checkpoints and n >= m:
            _, pmin = minimize(values, points[:n], gap)
            stats = diagnostics(points[:n], m, -pmin, probes)
            yield dict(seed=name, n=n, pmin=pmin, separation_ratio_min=ratio_min,
                       marginal_penalty_max=marginal_penalty_max,
                       mean_neg_min_before=p_sum / (n - m) if n > m else 0.0, **stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nmax", type=int, default=512)
    parser.add_argument("--mesh", type=int, default=64)
    parser.add_argument("--gap", type=float, default=1e-8)
    parser.add_argument("--probes", type=int, default=64)
    parser.add_argument("--starts", nargs="+", default=["origin", "random5", "cluster5", "paired5"],
                        choices=["origin", "random5", "cluster5", "paired5", "rational3"])
    args = parser.parse_args()
    if args.nmax < max(len(seed_points(s)) for s in args.starts):
        parser.error("--nmax must be at least the largest seed size")
    if args.mesh < 4 or args.probes < 2 or args.probes & (args.probes - 1) or args.gap <= 0:
        parser.error("use a mesh of at least 4, power-of-two probes, and a positive gap")
    writer = None
    for name in args.starts:
        for row in run(name, args.nmax, args.mesh, args.gap, args.probes):
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator="\n")
                writer.writeheader()
            writer.writerow({k: f"{v:.12g}" if isinstance(v, (float, np.floating)) else v
                             for k, v in row.items()})
            sys.stdout.flush()


if __name__ == "__main__":
    main()
