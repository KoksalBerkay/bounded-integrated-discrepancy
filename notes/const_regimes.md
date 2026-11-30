# Bernoulli energy scans by dyadic interval

For each interval \(2^{k-1}<n\le 2^k\), the scan records the maximum
and mean of \(E_n\). The [scanner](../experiments/greedy_exact.c)
minimizes a quadratic on each gap in double precision. It keeps the
first candidate in cyclic order unless a later candidate improves the
potential by more than \(10^{-15}\).

## Seed scans through \(2^{16}\)

The [two-point summary](../experiments/seed_scan2/summary.txt) covers
212 starts of the form \((0,\theta)\), using fractions \(p/q<1/2\)
with \(q<30\) and points \(\theta=i/200<1/2\). The columns are the
seed file, fitted slopes of the interval maxima and means over
\(k=10,\dots,16\), and the maximum and mean for the final interval.

The [three-point summary](../experiments/seed_scan3/summary.txt) covers
100 sampled starts. Its columns are the fitted slope of the maxima
over the same range and the maximum and mean for the final interval.
The individual run files for both scans are in the reproducibility
archive.

## Runs through \(2^{20}\)

The recorded [pair](../experiments/greedy_runs/big_0_0.3.txt) and
[five-point run](../experiments/greedy_runs/big_5seeds.txt) give mean
slopes of approximately \(0.0364\) and \(0.0362\) over \(k=16,\dots,20\).
Each row gives \(k\), the maximum, and the mean. These are finite-range
fits.

The [separate scan of uniform starting lists](const_report.md) reports
energy and discrepancy using natural logarithms.
