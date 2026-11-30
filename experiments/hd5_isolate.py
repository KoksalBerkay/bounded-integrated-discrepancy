"""Rational root isolation for the leaders suggested by hd5_run.py.

The integer polynomials and radius checks use no floating-point arithmetic.
Feed the output to hd5_global.cpp to certify the global comparisons.
"""

import argparse
import csv
import json
from fractions import Fraction

BITS = 2048
D = 1 << BITS
GLOBAL_BITS = 50
G = 1 << GLOBAL_BITS
TO_GLOBAL = D // G


def divide_nearest(a, b):
    if b <= 0:
        raise ArithmeticError("expected a positive denominator")
    return (2 * a + b) // (2 * b)


def short(u, modulus):
    return (u + modulus // 2) % modulus - modulus // 2


def orbit(z, modulus):
    x, y = z
    return [((x + i * (modulus // 8)) % modulus,
             (y + 5 * i * (modulus // 8)) % modulus) for i in range(8)]


def polynomial(center, points):
    x, y = center
    c = [[0] * 3 for _ in range(3)]
    for a, b in points:
        u, v = (x - a) % D - D // 2, (y - b) % D - D // 2
        p, q = (u*u + D*D//4, 2*u, 1), (v*v + D*D//4, 2*v, 1)
        for j in range(3):
            for k in range(3):
                c[j][k] += p[j] * q[k]
    return c


def derivatives(c, x, y):
    x2, y2 = x*x, y*y
    a = c[1][0] + c[1][1]*y + c[1][2]*y2
    b = c[2][0] + c[2][1]*y + c[2][2]*y2
    gx = a + 2*x*b
    gy = (c[0][1] + c[1][1]*x + c[2][1]*x2
          + 2*y*(c[0][2] + c[1][2]*x + c[2][2]*x2))
    hxy = c[1][1] + 2*c[1][2]*y + 2*x*(c[2][1] + 2*c[2][2]*y)
    return gx, gy, 2*b, hxy, 2*(c[0][2] + c[1][2]*x + c[2][2]*x2)


def newton(center, points):
    c = polynomial(center, points)
    x, y = 0, 0
    for _ in range(20):
        a, b, h, k, l = derivatives(c, x, y)
        if max(abs(a), abs(b)) <= 4 * len(points) * D**2:
            return (center[0] + x, center[1] + y), max(abs(x), abs(y))
        det = h*l - k*k
        x, y = x - divide_nearest(l*a-k*b, det), y - divide_nearest(h*b-k*a, det)
    raise ArithmeticError("Newton iteration failed to isolate a root near the guide")


def leaders(rows):
    points = [(0, 0)]
    radii = [0]
    previous_on_lines = True
    yield points[0], 0, 0, False, None
    for b, guide in enumerate(rows[1:], 1):
        prior = [p for leader in points for p in orbit(leader, D)]
        center, movement = newton(guide, prior)
        radius = 64 + (32*sum(radii) + b - 1) // b
        separation = min(abs(short(center[i] - pt[i], D))
                         for pt in prior for i in range(2))
        if separation <= 2*movement + radius + max(radii):
            raise ArithmeticError(f"cell boundary too near guide at {8*b+1}")
        if radius * 4 >= TO_GLOBAL:
            raise ArithmeticError("local radius too wide for global rounding bound")
        if not radius < center[0] < D//8 - radius:
            raise ArithmeticError(f"root not isolated inside quotient at {8*b+1}")
        on_line = abs(short(sum(center), D//4)) <= 2*radius
        if previous_on_lines and on_line:
            # R(x,y)=(-y,-x) fixes the exact leader coset when its root and
            # its reflected lift are in the same cusp-free cell.
            if separation <= 5*radius + max(radii):
                raise ArithmeticError("could not certify reflection fixedness")
        fixed = previous_on_lines and on_line
        yield center, radius, separation, previous_on_lines, fixed
        previous_on_lines = fixed
        points.append(tuple(v % D for v in center))
        radii.append(radius)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guide")
    parser.add_argument("--n", type=int, default=4096)
    parser.add_argument("--local", help="write high-precision isolating balls as JSON lines")
    args = parser.parse_args()
    with open(args.guide, newline="") as source:
        rows = [tuple(round(Fraction(r[key])*D) for key in ("x", "y"))
                for r in csv.DictReader(source)
                if int(r["n"]) % 8 == 1 and int(r["n"]) <= args.n]

    def write(local):
        print(GLOBAL_BITS, len(rows))
        for b, (center, radius, separation, reflection, fixed) in enumerate(leaders(rows)):
            x, y = (divide_nearest(v, TO_GLOBAL) % G for v in center)
            cell = separation // (2 * TO_GLOBAL) if b else 0
            if b and cell <= 8:
                raise ArithmeticError("cell too small for global exclusion")
            print(x, y, cell, int(reflection))
            if local:
                print(json.dumps(dict(n=8*b+1, denominator_bits=BITS,
                                      x=str(center[0]), y=str(center[1]),
                                      radius=str(radius), reflection_fixed=fixed)), file=local)
    if args.local:
        with open(args.local, "w") as local:
            write(local)
    else:
        write(None)


if __name__ == "__main__":
    main()
