"""Floating-point continuum experiment using the proved eight-point blocks."""

import argparse
import csv
import sys

import numpy as np

from hd2_continuum import factor, potential, refine_in_cell

H = np.column_stack((np.arange(8), 5 * np.arange(8) % 8)) / 8
INITIAL_ORDER = np.array([0, 4, 2, 6, 1, 5, 3, 7])
DIAGONAL = 5 / 36


def reduced(z):
    """Use the closed rectangle's left edge when reducing modulo H."""
    x, y = np.asarray(z) % 1
    j = int(8 * x)
    return np.array([x - j / 8, (y - 5 * j / 8) % 1])


def minimum(mesh, points, gap):
    """Branch and bound on [0,1/8] x [0,1], with continuous queries."""
    nx, ny = np.array(mesh.shape) - 1
    side = 1 / ny
    row, col = np.unravel_index(mesh.argmin(), mesh.shape)
    best = np.array([row, col]) * side
    score = mesh[row, col]
    offsets = np.array([[0, 1], [1, 0], [1, 1], [1, 2], [2, 1]])
    corners = np.stack([mesh[:-1, :-1], mesh[1:, :-1],
                        mesh[:-1, 1:], mesh[1:, 1:]], axis=-1).reshape(-1, 4)
    lower = np.indices((nx, ny)).reshape(2, -1).T * side
    for _ in range(25):
        candidate = refine_in_cell(best, points)
        improved = potential(candidate[None, :], points)[0]
        # The mesh and direct sum have slightly different rounding errors.
        if improved <= score + 5e-13:
            best, score = reduced(candidate), improved
        keep = corners.min(axis=1) - len(points) * side**2 / 4 < score - gap
        if not keep.any():
            return reduced(best)
        lower, corners = lower[keep], corners[keep]
        side /= 2
        queries = lower[:, None, :] + side * offsets
        samples = potential(queries.reshape(-1, 2), points).reshape(-1, 5)
        row, col = np.unravel_index(samples.argmin(), samples.shape)
        if samples[row, col] < score:
            best, score = queries[row, col], samples[row, col]
        a, b, c, d = corners.T
        l, u, mid, v, r = samples.T
        corners = np.concatenate([np.column_stack(q) for q in
                                  ((a, u, l, mid), (u, b, mid, r),
                                   (l, mid, c, v), (mid, r, v, d))])
        lower = np.concatenate([lower + side * np.array(q) for q in
                                ((0, 0), (1, 0), (0, 1), (1, 1))])
    raise RuntimeError("Search did not reach its target gap")


def generate(nmax, mesh_size, gap, start):
    grid = np.arange(mesh_size + 1) / mesh_size
    mesh = np.zeros((mesh_size // 8 + 1, mesh_size + 1))
    points = np.empty((nmax, 2))
    energy = 0.0
    for n in range(0, nmax, 8):
        if len(start) > n // 8:
            leader = start[n // 8]
        else:
            leader = minimum(mesh, points[:n], gap)
        block = (leader + H[INITIAL_ORDER]) % 1
        for k, z in enumerate(block[:nmax - n], n):
            old_pot = potential(z[None, :], points[:k])[0] if k else 0.0
            energy += DIAGONAL + 2 * old_pot
            points[k] = z
            yield k + 1, z[0], z[1], old_pot, energy
        mesh += (factor(grid[:mesh_size // 8 + 1, None, None] - block[:, 0]) *
                 factor(grid[None, :, None] - block[:, 1])).sum(axis=2) - 8 / 9


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=4096)
    parser.add_argument("--mesh", type=int, default=128)
    parser.add_argument("--gap", type=float, default=1e-11)
    parser.add_argument("--start", help="CSV to reuse for the initial block leaders")
    args = parser.parse_args()
    if args.n < 1 or args.mesh < 8 or args.mesh & (args.mesh - 1) or args.gap <= 0:
        parser.error("require n >= 1, a power-of-two mesh >= 8, and a positive gap")
    start = [(0.0, 0.0)]
    if args.start:
        with open(args.start, newline="") as source:
            start = [(float(r["x"]), float(r["y"])) for r in csv.DictReader(source)
                     if int(r["n"]) % 8 == 1]
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("n", "x", "y", "insertion_potential", "energy"))
    out.writerows(generate(args.n, args.mesh, args.gap, start))


if __name__ == "__main__":
    main()
