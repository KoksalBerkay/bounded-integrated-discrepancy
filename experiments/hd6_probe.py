"""Check the proposed temporal identities and the nested density example."""
import argparse
import csv
import math
import sys
from pathlib import Path

import numpy as np

from hd2_continuum import DIAGONAL, factor

G = 1 << 50


def points_from_roots(path):
    with open(path) as source:
        m, n = map(int, source.readline().split())
        if m == 50:
            assert n * 8 == 4096
            leaders = np.array([tuple(map(int, line.split()[:2])) for line in source])
            order = np.array([0, 4, 2, 6, 1, 5, 3, 7])
            shifts = np.column_stack((order, 5 * order % 8)) * (G // 8)
            return 1, ((leaders[:, None, :] + shifts) % G).reshape(-1, 2)
        points = np.array([tuple(map(int, line.split()[:2])) for line in source])
        if len(points) != n:
            raise ValueError("truncated path")
        return m, points


def tent(d, width):
    return np.maximum(1 - np.abs((d + .5) % 1 - .5) / width, 0.)


def shift_factor(d, width):
    return .5 * (factor(d + width) + factor(d - width))


def step_scores(points, m, widths):
    """Return site scores and independent endpoint residual pair sums."""
    out = np.empty((len(points), 3 * len(widths) + 1))
    out[:m] = np.nan
    residuals = np.zeros((len(points) + 1, 3 * len(widths)))
    energy = np.zeros(len(points) + 1)
    for j, z in enumerate(points):
        d = z - points[:j]
        f, g = factor(d).T
        p = j / 9 - np.dot(f, g)
        energy[j+1] = energy[j] + DIAGONAL - 2*p
        if j >= m:
            out[j, 0] = p
        for i, (h, k) in enumerate(widths):
            ht, kt = tent(d[:, 0], h) - h, tent(d[:, 1], k) - k
            bx, by = shift_factor(d[:, 0], h), shift_factor(d[:, 1], k)
            if j >= m:
                out[j, 3*i+1:3*i+4] = np.dot(ht, g), np.dot(f, kt), np.dot(ht, kt)
            rx = (.5 - factor(h)) * .5 + 2*np.dot(f-bx, g)
            ry = (.5 - factor(k)) * .5 + 2*np.dot(f, g-by)
            rxy = (.5 - factor(h)) * (.5 - factor(k)) + 2*np.dot(f-bx, g-by)
            residuals[j+1, 3*i:3*i+3] = residuals[j, 3*i:3*i+3] + (rx, ry, rxy)
    return energy, out, residuals


def density_test():
    c, d = 32/35, 512/385
    rho, baseline = 1/32, 5/72
    q = lambda h: c*h*(1-c*h)
    e = (d/rho)**2
    print("log2_mass,h_times_mass_eighth,amplitude,rescaled_positive_square_bound,"
          "rescaled_energy_error,density_to_mass_bound")
    for k in (56, 64, 80, 96):
        t = 2.**k
        target = t**.25
        step = target * math.expm1(.25 * math.log1p(1/t))
        p = baseline - step/2
        lo, hi = 0., rho
        assert (d/hi)**2 + e*((p-q(hi))/q(rho))**2 < target
        for _ in range(80):
            h = (lo + hi)/2
            a = (p - q(h))/q(rho)
            if (d/h)**2 + e*a*a > target:
                lo = h
            else:
                hi = h
        s = 2.**math.ceil(math.log2(2*h))
        x = np.linspace(-.5, .5, 8192, endpoint=False) + .5/8192
        local_positive_square = (np.mean(np.maximum(1-x*x, 0)**6))**2 * h*h / s**4
        bound = (6/h**2)**2 + a*(6/rho**2)**2
        print(f"{k},{h*t**.125:.10g},{a:.10g},{local_positive_square/target:.10g},"
              f"{((d/h)**2 + e*a*a)/target-1:.3g},{bound/t:.10g}")


def temporal_rows(path):
    m, coords = points_from_roots(path)
    widths = ((1/8, 1/8), (1/16, 1/16), (1/64, 1/16))
    energy, scores, res = step_scores(coords/G, m, widths)
    for last in (128, 256, 512, 1024, 2048, 4096):
        if last > len(coords):
            break
        for first in (m, last//2):
            p = scores[first:last, 0]
            sums = scores[first:last, 1:].mean(axis=0)
            drift = (res[last] - res[first]) / (last-first)
            for i, (h, k) in enumerate(widths):
                wx, wy, mixed = sums[3*i:3*i+3]
                ax, ay, axy = drift[3*i:3*i+3]
                predicted = ((ax-.5*h*(1-h))/(2*h), (ay-.5*k*(1-k))/(2*k),
                             (axy-h*k*(1-h)*(1-k))/(2*h*k))
                mismatch = np.max(np.abs(np.array(predicted)-(wx, wy, mixed)))
                yield [first, last, h, k, p.mean(), np.abs(p - DIAGONAL/2).mean(),
                       np.mean(p < DIAGONAL/2), wx, wy, mixed, mismatch, energy[last]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="*", type=Path)
    args = parser.parse_args()
    if not args.path:
        density_test()
        return
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("path", "first", "last", "h", "k", "mean_p", "mean_abs_p_minus_half_kappa",
                  "growth_fraction", "weighted_x", "weighted_y", "mixed", "identity_error", "energy_last"))
    for path in args.path:
        for row in temporal_rows(path):
            out.writerow([path.name, *row])


if __name__ == "__main__":
    main()
