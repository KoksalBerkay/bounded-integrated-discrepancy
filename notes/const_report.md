# Energy and discrepancy for uniform starting lists

Here \(D_n\) is the unnormalised arc count discrepancy. All logarithms in the output below are natural.

## Empirical results

The binary reference uses the exact one-point formula in the supplement at every \(n\le1{,}048{,}576\), then converts to floating point for the ratios and means. The arbitrary-seed scanner minimizes over stationary gap vertices in double precision, with a compensated sum for \(c\) and the first strictly improving vertex in scan order. It records every \(n\), with shell extrema, means and their associated indices, plus each power of two. Each step scans all candidate ranks and uses \(O(n)\) memory. The full run costs \(O(N^2)\). Six short runs through \(n=128\) passed an independent Fraction replay that enumerates actual gap vertices and recomputes energies by the double sum. The largest coordinate difference from a verified minimizing continuation was \(1.18\cdot10^{-16}\). The long runs are numerical, and candidates within \(10^{-10}\) in \(Q_n\) of the computed best are counted as near ties. The counter is a diagnostic rather than a certified rounding bound. [Exact binary scan](../experiments/const_vdc.py), [C++ scanner](../experiments/const_scan.cpp), [Fraction replay](../experiments/const_validate.py).

I used one independently generated uniform seed for each \(m=2,\dots,20\) through \(2^{17}\), ten additional starts through \(10^5\) (two more each at \(m=2,5,10,15,20\)), and extended three runs from the first group. The random points are uniform on a \(2^{-44}\) grid. Structured controls use a genuine dyadic prefix, a nearly antipodal two-point seed, and 20 points in a cluster. The \(m=1\) formula covers every initial position by rotation and agrees with a randomly positioned one-point control through \(2^{14}\). [Uniform runs](../experiments/const_random.csv), [Replicates](../experiments/const_replicates.csv), [Extensions](../experiments/const_long.csv), [Controls](../experiments/const_structured.csv), [Single-seed data](../experiments/const_vdc.csv).

For a row ending at \(N=2^j\), the shell is \(N/2<n\le N\). The middle entry of each triple is the mean. For the pooled uniform row the two outer entries give the range over all runs, while the middle entry shows the range of shell means. The observed extrema are finite-window values.

| Run | \(N\) | \(E_n/\log n\), min / mean / max | \(D_n/\log n\), min / mean / max |
|---|---:|---:|---:|
| Single seed, exact formula | 131,072 | .014144 / .072628 / .094399 | .0849 / .4358 / .5664 |
| Single seed, exact formula | 524,288 | .012655 / .071277 / .092851 | .0759 / .4277 / .5571 |
| Single seed, exact formula | 1,048,576 | .012022 / .070706 / .092197 | .0721 / .4242 / .5532 |
| Uniform, all 19 starts | 131,072 | .052024 / [.063556, .063678] / .076289 | .3831 / [.4460, .4466] / .5578 |
| Uniform, \(m=2\) extension | 524,288 | .052421 / .062372 / .073148 | .3832 / .4399 / .5297 |
| Uniform, \(m=10\) extension | 524,288 | .051710 / .062379 / .073325 | .3876 / .4399 / .5207 |
| Uniform, \(m=20\) extension | 262,144 | .052842 / .062988 / .074245 | .3852 / .4429 / .5296 |
| Clustered, \(m=20\) | 131,072 | .053312 / .063621 / .075048 | .3886 / .4462 / .5360 |
| Near-antipodal, \(m=2\) | 131,072 | .018145 / .064639 / .077250 | .2321 / .4446 / .5519 |

For the ten replicates, in the incomplete shell \(65{,}536<n\le100{,}000\), energy shell means ranged from .063763 to .063818. The smallest minimum and largest maximum over those runs were .051950 and .076136. For discrepancy, the same three summaries were [.4466, .4475], .3844 and .5379.

On the subsequence \(n=2^j\), the data give the following pairs \((E_n/\log n,\ D_n/\log n)\).

| \(j\) | Single seed | Uniform \(m=2\) | Uniform \(m=10\) | Uniform \(m=20\) |
|---:|---:|---:|---:|---:|
| 16 | (.01503, .0902) | (.05916, .4445) | (.06207, .4607) | (.06956, .4815) |
| 17 | (.01414, .0849) | (.06140, .4411) | (.06715, .4380) | (.06808, .4304) |
| 18 | (.01336, .0801) | (.06020, .4570) | (.05974, .4114) | (.06364, .4454) |
| 19 | (.01266, .0759) | (.06471, .4360) | (.05970, .4293) | |
| 20 | (.01202, .0721) | | | |

At \(n=2^{17}\) the full 19-run ranges were [.05772, .07055] for energy and [.4176, .4761] for discrepancy. At this cutoff the structured dyadic prefix reproduces the single-seed statistics. Even the single-seed shell maxima are still far above their proved asymptotic values at \(2^{20}\). Comparisons at a matched \(n\) are more informative here than comparing one finite window to an asymptotic constant.

The longer uniform scans show a narrow band of shell means, with a slow decline from about .06435 at \(2^{16}\) to .06238 at \(2^{19}\) for energy. They retain pronounced finite-window extrema. Their powers of two are inside the band of ordinary values and well above those of the dyadic control. This is evidence against a universal pointwise dyadic profile. The data do not establish different limsups, positive liminfs for uniform seeds, or convergence along powers of two.

**Dyadic diagnostics.** For each computed step after the first insertion the code recovers the odd integer \(z=2n(x_{n+1}-x_n)\) by rounding within \(10^{-5}\) of an integer. Its reduced denominator is a power of two exactly when the odd part of \(n\) divides \(z\). On odd \(n\) the code tests antipodality by \(|z|=n\). The control with a genuine dyadic prefix passes both tests on all steps. In the last full shell of the 19 uniform runs there were only 20 antipodal steps out of 622,592 odd steps and 112 dyadic steps out of 1,245,165 counted steps. In the two \(2^{19}\) extensions the last shell has one antipodal step per run out of 131,072 odd steps. The near-antipodal seed \(\{0,1/2+2^{-20}\}\) passes every odd test in the shell ending at \(2^{15}\), 8,765 of 16,384 in the next shell, then 14 of 32,768 in the shell ending at \(2^{17}\). The transients depend strongly on the starting set even though the late uniform results show little dependence on \(m\). These counts describe the computed paths.

To reproduce from the repo root, compile the scanner and run any of the four suites individually. The runner applies an 18-minute timeout per trajectory. Choose the output filename to preserve the recorded data.

~~~sh
c++ -std=c++17 -O3 experiments/const_scan.cpp -o experiments/const_scan_bin
python3 -B experiments/const_validate.py ./experiments/const_scan_bin
python3 -B experiments/const_vdc.py 1048576 > experiments/const_vdc_replay.csv
python3 -B experiments/const_batch.py ./experiments/const_scan_bin all experiments/const_random_replay.csv
~~~

The remaining suite names are `replicates`, `long`, and `structured`. Each output block contains the seed coordinates, the exact size of the run, and the shell and power records. [Batch runner](../experiments/const_batch.py).
