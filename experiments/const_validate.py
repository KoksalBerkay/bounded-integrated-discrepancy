"""Replay short scanner runs against exact Fraction gap minima and energies."""
import argparse
from bisect import insort
import csv
from fractions import Fraction as F
import subprocess

SEEDS = (
    [0.0],
    [0.375],
    [0.0, 0.5],
    [0.0, 0.50000095367431640625],
    [0.0625, 0.1875, 0.5, 0.75],
    [0.03190144901988634, 0.212718352370306, 0.383935522963714,
     0.6562250125840015, 0.7456327725815073, 0.9318468672624392],
)


def gap_minima(points):
    """Enumerate only stationary points in the original circular gaps."""
    n = len(points)
    c = sum(points) - F(n, 2)
    prefix = F(0)
    candidates = {}
    for j in range(1, n + 1):
        left = points[j - 1]
        right = points[j] if j < n else points[0] + 1
        prefix += left
        vertex = (c + j) / n
        if left < vertex < right:
            candidates[vertex % 1] = n * vertex**2 / 2 - prefix
    # All scores have the same constant, including in the circular end gap.
    best = max(candidates.values())
    return [p for p, score in candidates.items() if score == best]


def direct_stats(points):
    energy = F(0)
    for a in points:
        for b in points:
            d = (a - b) % 1
            energy += d**2 - d + F(1, 6)
    c = sum(points) - F(len(points), 2)
    extremizers = [c + j - len(points) * p for j, p in enumerate(points)]
    discrepancy = 1 + max(extremizers) - min(extremizers)
    return energy, discrepancy


def distance(a, b):
    return abs(float((a - b + F(1, 2)) % 1 - F(1, 2)))


def validate(binary, seed, limit):
    result = subprocess.run(
        [binary, str(len(seed)), str(limit), "0", "stdin", "trace"],
        input=" ".join(map(repr, seed)),
        text=True, capture_output=True, check=True, timeout=60,
    )
    points = sorted(map(F, seed))
    max_error = 0.0
    for kind, *fields in csv.reader(result.stdout.splitlines()):
        if kind == "power" and fields[0].isdigit():
            assert int(fields[0]) == len(points)
            e, d = direct_stats(points)
            assert abs(float(fields[1]) - float(e)) < 5e-13
            assert abs(float(fields[3]) - float(d)) < 5e-13
        elif kind == "point":
            assert int(fields[0]) == len(points) + 1
            actual = F(float(fields[1]))
            exact = min(gap_minima(points), key=lambda p: distance(p, actual))
            max_error = max(max_error, distance(exact, actual))
            assert max_error < 5e-14
            insort(points, exact)
    assert len(points) == limit
    print(f"m={len(seed)}, N={limit}, largest position error={max_error:.3g}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--limit", type=int, default=128)
    args = parser.parse_args()
    for seed in SEEDS:
        validate(args.binary, seed, args.limit)


if __name__ == "__main__":
    main()
