"""Certify local stationary roots for the generic full-torus paths.

The separate C++ verifier tests global minimality using these root enclosures.
"""
import argparse
from itertools import islice
from pathlib import Path

from hd5_isolate import G, divide_nearest, derivatives, short

D = 1 << 448
TO_GLOBAL = D // G


def polynomial(center, points):
    c = [[0] * 3 for _ in range(3)]
    for a, b in points:
        u, v = (center[0] - a) % D - D//2, (center[1] - b) % D - D//2
        f, g = u*u + D*D//4, v*v + D*D//4
        c[0][0] += f*g
        c[0][1] += f*2*v
        c[0][2] += f
        c[1][0] += 2*u*g
        c[1][1] += 4*u*v
        c[1][2] += 2*u
        c[2][0] += g
        c[2][1] += 2*v
        c[2][2] += 1
    return c


def newton(c, n):
    x, y = 0, 0
    for _ in range(20):
        a, b, xx, xy, yy = derivatives(c, x, y)
        if max(abs(a), abs(b)) <= 4*n*D**2:
            return x, y
        det = xx*yy - xy*xy
        x -= divide_nearest(yy*a - xy*b, det)
        y -= divide_nearest(xx*b - xy*a, det)
    raise ArithmeticError("Newton refinement did not converge")


def isolate(seeds, guide):
    points = [(x * TO_GLOBAL, y * TO_GLOBAL) for x, y in seeds]
    radius_sum = radius_max = 0
    yield from ((x, y, 0) for x, y in seeds)
    for i, q in enumerate(guide, len(points)):
        q = tuple(u * TO_GLOBAL for u in q)
        offset = newton(polynomial(q, points), i)
        p = tuple((u + v) % D for u, v in zip(q, offset))
        r = 64 + (24 * radius_sum + i - 1) // i
        margin = min(abs(short(p[axis] - z[axis], D))
                     for z in points for axis in range(2))
        if margin <= r + radius_max or 4 * r >= TO_GLOBAL:
            raise ArithmeticError(f"local enclosure cannot be certified at {i+1}")
        gx, gy, xx, xy, yy = derivatives(polynomial(p, points), 0, 0)
        if max(abs(gx), abs(gy)) > 4 * i * D**2:
            raise ArithmeticError(f"nominal gradient too large at {i+1}")
        # Hessian of the true potential is >= n/8 on the entire root ball.
        # Each entry changes by at most 4*(r+r_max)/D per summand.
        if 8 * (min(xx, yy) - abs(xy) - 8 * i * (r + radius_max) * D) < i * D**2:
            raise ArithmeticError(f"local Hessian bound failed at {i+1}")
        rounded = tuple(divide_nearest(u, TO_GLOBAL) % G for u in p)
        # All smooth cells of the true sum are convex. This checked
        # neighborhood is an interior subset of the stationary root's cell.
        yield *rounded, margin // (2 * TO_GLOBAL)
        points.append(p)
        radius_sum += r
        radius_max = max(radius_max, r)


def read_points(lines):
    for line in lines:
        yield tuple(map(int, line.split()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("guide", type=Path)
    parser.add_argument("--n", type=int)
    args = parser.parse_args()
    with args.seed.open() as seed_file, args.guide.open() as guide_file:
        m, horizon = map(int, seed_file.readline().split())
        n = args.n if args.n is not None else horizon
        seeds = list(read_points(seed_file))
        if len(seeds) != m or not m <= n <= horizon:
            parser.error("inconsistent seed or horizon")
        print(m, n)
        count = 0
        for count, (x, y, margin) in enumerate(
                isolate(seeds, islice(read_points(guide_file), n-m)), 1):
            print(f"{x} {y}" if count <= m else f"{x} {y} {margin}")
        if count != n:
            raise ArithmeticError("truncated guide")


if __name__ == "__main__":
    main()
