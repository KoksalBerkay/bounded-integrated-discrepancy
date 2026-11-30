"""Two shifted lattice quadratures for coarse positive tent squares."""
import argparse
import csv
import sys
from pathlib import Path

import numpy as np

from hd6_probe import G, points_from_roots, tent


def moments(points, sites):
    n = len(points)
    jmax = max(1, (n-1).bit_length())
    widths = 2.**-np.arange(1, jmax+1)
    x, y = (sites[:, None, :] - points[None, :, :]).transpose(2, 0, 1)
    # Sparse support is not assumed when comparing the tent against its mean.
    left, right = [[tent(d, h) for h in widths] for d in (x, y)]
    marginal = sum(np.mean(np.maximum(t.sum(axis=1)-n*h, 0)**2)
                   for axis in (left, right) for h, t in zip(widths, axis))
    mixed = 0.
    for j, a in enumerate(left, 1):
        for k, b in enumerate(right, 1):
            if j+k+max(j,k) < 2*jmax:
                r = np.einsum("ij,ij->i", a, b) - n*2.**-(j+k)
                mixed += np.mean(np.maximum(r, 0)**2)
    return marginal, mixed


def window_moments(points, sites):
    jmax = max(1, (len(points)-1).bit_length())
    widths = 2.**-np.arange(jmax+1)
    depth = np.arange(jmax+1)
    i, j = np.meshgrid(depth, depth, indexing="ij")
    means = widths[:, None, None] * widths[None, :, None]
    marginal = (i == 0) ^ (j == 0)
    masks = []
    for level in range(jmax+1):
        available = (i <= level) & (j <= level)
        masks.append((marginal & available,
                      (i > 0) & (j > 0) & available & (i+j+np.maximum(i,j) < 2*level)))
    fields = np.zeros((jmax+1, jmax+1, len(sites)))
    totals = np.zeros(2)
    first = 256
    for n, p in enumerate(points, 1):
        distance = np.abs((sites-p+.5) % 1 - .5).T[:, None, :]
        x, y = np.maximum(1-distance/widths[None, :, None], 0.)
        x[0], y[0] = 1., 1.
        fields += x[:, None, :]*y[None, :, :] - means
        if first <= n < 2*first:
            for axis, mask in enumerate(masks[max(1, (n-1).bit_length())]):
                positive = np.maximum(fields[mask], 0)
                totals[axis] += (positive**2).sum()/len(sites)
        if n+1 == 2*first:
            yield first, n+1, *totals/first
            totals.fill(0)
            first *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="+", type=Path)
    parser.add_argument("--windows", action="store_true")
    args = parser.parse_args()
    base = np.arange(1024)
    sites = np.column_stack((base, 421*base % len(base))) / len(base)
    shifts = np.array([[.23637, .46823], [.51937, .83591]])
    out = csv.writer(sys.stdout, lineterminator="\n")
    columns = ("first", "last") if args.windows else ("n",)
    out.writerow(("path", "phase", *columns, "marginal_positive_squares",
                  "coarse_mixed_positive_squares"))
    for path in args.path:
        _, coords = points_from_roots(path)
        points = coords / G
        for phase, shift in enumerate(shifts):
            queries = (sites+shift) % 1
            if args.windows:
                rows = window_moments(points, queries)
            else:
                rows = ((n, *moments(points[:n], queries))
                        for n in (256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096)
                        if n <= len(points))
            for row in rows:
                out.writerow([path.name, phase, *row])
                sys.stdout.flush()


if __name__ == "__main__":
    main()
