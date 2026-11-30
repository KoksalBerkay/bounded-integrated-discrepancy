"""Integer energy bounds and translated dyadic net tests for a certified path."""

import argparse
import csv
import sys
from fractions import Fraction

from hd5_isolate import orbit

INTERNAL_ORDER = (0, 4, 2, 6, 1, 5, 3, 7)
BLOCK_ENERGY = Fraction(313, 1152)


def projection_ranks(points, axis, unit):
    n = len(points)
    order = sorted(range(n), key=lambda i: points[i][axis])
    ranks = [0] * n
    deviation = []
    for j, i in enumerate(order):
        u = points[i][axis]
        # The first leader and its orbit have exact dyadic coordinates.
        if j and u - points[order[j-1]][axis] <= 2:
            raise ArithmeticError("coordinate order unresolved")
        if i >= 8 and min(u, unit-u) <= 1:
            raise ArithmeticError("coordinate wrap unresolved")
        ranks[i] = j
        deviation.append(u*n - j*unit)
    return ranks, max(deviation) - min(deviation)


def translate_test(points, m, unit):
    """Number of viable x,y shifts of the projection BIN LABELS."""
    n = len(points)
    x, dx = projection_ranks(points, 0, unit)
    y, dy = projection_ranks(points, 1, unit)
    if max(dx, dy) - 2*n >= unit:
        return dx, dy, 0
    if max(dx, dy) + 2*n >= unit:
        raise ArithmeticError("feasibility of projected bin labelling unresolved")

    def ok(k, l):
        for j in range(1, m):
            bx, by = 1 << (m-j), 1 << j
            boxes = {(((u+k) % n)//bx, ((v+l) % n)//by) for u, v in zip(x, y)}
            if len(boxes) != n:
                return False
        return True

    return dx, dy, sum(ok(k, l) for k in range(n) for l in range(n))


def origin_test(points, m, unit):
    n = len(points)
    for axis in (0, 1):
        for p in points[8:]:
            remainder = p[axis]*n % unit
            if min(remainder, unit-remainder) <= n:
                raise ArithmeticError("origin bin boundary unresolved")
    for j in range(m+1):
        boxes = {(x*(1 << j)//unit, y*(1 << (m-j))//unit) for x, y in points}
        if len(boxes) != n:
            return False
    return True


def fixed_factor(t, unit):
    t = t % unit - unit//2
    return t*t//unit + unit//4


def inspect(centers, unit):
    seed_block = orbit((0, 0), unit)
    for m, energy in enumerate((Fraction(5, 36), Fraction(13, 72), Fraction(73, 288))):
        n = 1 << m
        points = [seed_block[j] for j in INTERNAL_ORDER[:n]]
        dx, dy, pair_count = translate_test(points, m, unit)
        yield (n, f"{float(energy):.10f}", "0", f"{dx/unit:.8f}", f"{dy/unit:.8f}",
               int(origin_test(points, m, unit)), pair_count)

    points = []
    energy = Fraction(0)
    for b, leader in enumerate(centers):
        x, y = leader
        total = sum(fixed_factor(x-u, unit)*fixed_factor(y-v, unit)//unit
                    for u, v in points)
        energy += BLOCK_ENERGY + 16*(Fraction(total, unit) - Fraction(len(points), 9))
        neighbors = orbit(leader, unit)
        points.extend(neighbors[j] for j in INTERNAL_ORDER)
        n = len(points)
        if n & (n-1):
            continue
        error = Fraction(4*n*n, unit)
        m = n.bit_length()-1
        dx, dy, pair_count = translate_test(points, m, unit)
        yield (n, f"{float(energy):.10f}", f"{float(error):.3g}",
               f"{dx/unit:.8f}", f"{dy/unit:.8f}", int(origin_test(points, m, unit)), pair_count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centers")
    args = parser.parse_args()
    with open(args.centers) as source:
        bits, count = map(int, source.readline().split())
        centers = [tuple(map(int, line.split()[:2])) for line in source]
    if count != len(centers):
        raise ArithmeticError("center data incomplete")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("n", "energy_center", "energy_error_before_display_rounding",
                     "x_bin_spread", "y_bin_spread", "origin_net", "translated_bin_label_pairs"))
    writer.writerows(inspect(centers, 1 << bits))


if __name__ == "__main__":
    main()
