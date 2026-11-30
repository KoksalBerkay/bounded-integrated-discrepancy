"""Scan exact binary van der Corput energy and arc discrepancy through N.

Each discrepancy is stored as an integer with common denominator 2**bits.
Only divisions by 6 and log(n), and the reported averages, use floating point.
Shells use 2**(j-1) < n <= 2**j, matching const_scan.cpp.
"""
import argparse
import csv
import sys

import numpy as np


def discrepancy_numerator(n, bits):
    result = n.copy()  # exact tail beyond scale bits, in units of 2**(-bits)
    for j in range(1, bits + 1):
        width = 1 << j
        residue = n % width
        result += np.minimum(residue, width - residue) << (bits - j)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=1048576)
    args = parser.parse_args()
    if not 2 <= args.limit <= 2**25:
        parser.error("limit must be between 2 and 2**25")
    n = np.arange(2, args.limit + 1, dtype=np.int64)
    bits = args.limit.bit_length()
    numerator = discrepancy_numerator(n, bits)
    d = numerator / (1 << bits)
    ratios = d / np.log(n)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["run", "one-seed-formula", 1, args.limit, 0])
    out.writerow(["power", "n", "E", "E_log", "D", "D_log"])
    out.writerow(
        ["shell", "last", "Emin", "nEmin", "Emax", "nEmax", "Emean",
         "Dmin", "nDmin", "Dmax", "nDmax", "Dmean"]
    )
    start = 2
    for j in range(1, bits + 1):
        end = min(1 << j, args.limit)
        shell = ratios[start - 2 : end - 1]
        center = shell.mean()
        low, high = int(shell.argmin()), int(shell.argmax())
        if end == (1 << j):
            assert numerator[end - 2] == (1 << bits)
            out.writerow(["power", end, 1 / 6, ratios[end - 2] / 6, 1, ratios[end - 2]])
        out.writerow(
            ["shell", end, shell[low] / 6, low + start, shell[high] / 6, high + start,
             center / 6, shell[low], low + start, shell[high], high + start, center]
        )
        if end == args.limit:
            break
        start = end + 1


if __name__ == "__main__":
    main()
