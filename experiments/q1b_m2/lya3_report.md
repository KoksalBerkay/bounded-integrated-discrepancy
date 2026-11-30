# Empirical period-averaged detail by seed history

The six requested classes and the separate singleton reference were run by the same exact-greedy rule through n=131,072. Depth thresholds and maxima below are finite-horizon measurements.

## Period averages by history class

Geometric-grid maxima of `10³(Dbar − 1/24)`. Values within `1e-8` of the barrier are shown as ≈0.

| Class | Seeds | s=1/64 | s=1/128 | s=1/256 | s=1/512 | s=1/1024 |
| --- | --- | --- | --- | --- | --- | --- |
| random | 30 | -9.082514 | -9.927666 | -11.533431 | -12.329932 | -13.104624 |
| near_binary | 8 | -4.081164 | -5.457221 | -6.990169 | -8.534437 | -9.118848 |
| lattice | 7 | -0.751728 | -6.68803 | -6.69369 | -7.766777 | -9.965927 |
| dyadic | 3 | -9.868834 | -11.376392 | -12.326682 | -12.859582 | -13.089157 |
| rational | 28 | -8.834846 | -10.535943 | -11.000091 | -12.43315 | -13.189135 |
| stress | 6 | -6.646651 | -7.719791 | -9.464735 | -8.534437 | -11.67305 |
| reference | 1 | -10.416667 | -10.416667 | -10.416667 | -10.416667 | -10.416296 |

| Class | s | Samples | Max excess × 10³ | p99 Dbar | Mean Dbar | ns at max | History | n at max |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| random | 1/64 | 11730 | -9.082514 | 0.03056020 | 0.02676549 | 642.75 | rnd09 | 41136 |
| random | 1/128 | 9780 | -9.927666 | 0.02958893 | 0.02693118 | 75.2890625 | rnd18 | 9637 |
| random | 1/256 | 7830 | -11.533431 | 0.02886798 | 0.02702331 | 46.75 | rnd27 | 11968 |
| random | 1/512 | 5880 | -12.329932 | 0.02840719 | 0.02707604 | 245.146484 | rnd27 | 125515 |
| random | 1/1024 | 3930 | -13.104624 | 0.02802235 | 0.02708835 | 38.8876953 | rnd06 | 39821 |
| near_binary | 1/64 | 3128 | -4.081164 | 0.03124999 | 0.02784588 | 512 | near3_e5 | 32768 |
| near_binary | 1/128 | 2608 | -5.457221 | 0.03125009 | 0.02772200 | 47.7734375 | near2_e5 | 6115 |
| near_binary | 1/256 | 2088 | -6.990169 | 0.03125005 | 0.02751162 | 512 | near2_e6 | 131072 |
| near_binary | 1/512 | 1568 | -8.534437 | 0.03125161 | 0.02739946 | 32 | near3_e6 | 16384 |
| near_binary | 1/1024 | 1048 | -9.118848 | 0.03081931 | 0.02721818 | 64 | near2_e6 | 65536 |
| lattice | 1/64 | 2737 | -0.751728 | 0.03186661 | 0.02568692 | 435.234375 | lattice48 | 27855 |
| lattice | 1/128 | 2282 | -6.68803 | 0.03159598 | 0.02632370 | 68.296875 | lattice24 | 8742 |
| lattice | 1/256 | 1827 | -6.69369 | 0.03093385 | 0.02674825 | 68.296875 | lattice48 | 17484 |
| lattice | 1/512 | 1372 | -7.766777 | 0.03043761 | 0.02697075 | 76.9375 | lattice48 | 39392 |
| lattice | 1/1024 | 917 | -9.965927 | 0.02975952 | 0.02703479 | 87.6162109 | lattice48 | 89719 |
| dyadic | 1/64 | 1173 | -9.868834 | 0.03047822 | 0.02671298 | 879.9375 | dyadic3 | 56316 |
| dyadic | 1/128 | 978 | -11.376392 | 0.02945618 | 0.02691743 | 69.0390625 | dyadic3 | 8837 |
| dyadic | 1/256 | 783 | -12.326682 | 0.02895453 | 0.02704597 | 38.0546875 | dyadic3 | 9742 |
| dyadic | 1/512 | 588 | -12.859582 | 0.02838180 | 0.02703522 | 177.140625 | dyadic3 | 90696 |
| dyadic | 1/1024 | 393 | -13.089157 | 0.02807421 | 0.02708382 | 97.6386719 | dyadic2 | 99982 |
| rational | 1/64 | 10948 | -8.834846 | 0.03055632 | 0.02674946 | 59.328125 | rat8_9 | 3797 |
| rational | 1/128 | 9128 | -10.535943 | 0.02969171 | 0.02694299 | 51.5390625 | rat8_11 | 6597 |
| rational | 1/256 | 7308 | -11.000091 | 0.02886970 | 0.02703475 | 328.414062 | rat1_9 | 84074 |
| rational | 1/512 | 5488 | -12.43315 | 0.02833229 | 0.02706511 | 138.082031 | rat8_9 | 70698 |
| rational | 1/1024 | 3668 | -13.189135 | 0.02803803 | 0.02709468 | 76.9384766 | rat2_11 | 78785 |
| stress | 1/64 | 2078 | -6.646651 | 0.03235230 | 0.02647575 | 51.53125 | stress_64_eps3_adv3_1263 | 3298 |
| stress | 1/128 | 1840 | -7.719791 | 0.03135080 | 0.02686154 | 76.9375 | stress_64_lattice12_lattice_2464 | 9848 |
| stress | 1/256 | 1563 | -9.464735 | 0.03031217 | 0.02695206 | 64 | stress_128_eps2_near_binary_8131 | 16384 |
| stress | 1/512 | 1176 | -8.534437 | 0.02927724 | 0.02700965 | 32 | stress_128_eps2_near_binary_8131 | 16384 |
| stress | 1/1024 | 786 | -11.67305 | 0.02868649 | 0.02711541 | 32 | stress_128_eps2_near_binary_8131 | 32768 |
| reference | 1/64 | 391 | -10.416667 | 0.03125000 | 0.03124731 | 512 | binary | 32768 |
| reference | 1/128 | 326 | -10.416667 | 0.03125000 | 0.03124666 | 256 | binary | 32768 |
| reference | 1/256 | 261 | -10.416667 | 0.03125000 | 0.03124578 | 128 | binary | 32768 |
| reference | 1/512 | 196 | -10.416667 | 0.03125000 | 0.03124454 | 64 | binary | 32768 |
| reference | 1/1024 | 131 | -10.416296 | 0.03124998 | 0.03124215 | 32.3486328 | binary | 33125 |

The percentiles and means pool geometric time samples within each class and scale. Each average uses all consecutive states in its period, starting after the seed. The geometric grid has 64 samples per octave, rounded to integer n, plus exact reference depths and endpoints.

### Every-step period maxima

Each rolling period was also scanned at every integer endpoint. These maxima use the same units as the geometric-grid table. A short burst can lie between two geometric samples, especially at the deepest observed ratios ns.

| Class | Seeds | s=1/64 | s=1/128 | s=1/256 | s=1/512 | s=1/1024 |
| --- | --- | --- | --- | --- | --- | --- |
| random | 30 | -7.166682 | -9.91086 | -11.093515 | -12.267199 | -13.061913 |
| near_binary | 8 | -1.927961 | -5.12253 | -4.567761 | -6.104976 | -6.638804 |
| lattice | 7 | +0.672825 | -1.994122 | -5.006103 | -7.157935 | -9.604648 |
| dyadic | 3 | -8.006948 | -9.784355 | -11.619334 | -12.338955 | -12.875342 |
| rational | 28 | -7.103012 | -8.904583 | -10.73526 | -12.294028 | -13.043113 |
| stress | 6 | +0.502636 | -5.004158 | -6.661017 | -8.425542 | -11.67305 |
| reference | 1 | -10.414986 | -10.415035 | -10.415221 | -10.415257 | -10.41526 |

### Endpoint binary matches

An endpoint is binary-matched if its circle configuration agrees up to rotation or reflection with the van der Corput prefix of the same size at absolute coordinate tolerance `1e-9`. The test uses the ordered cyclic gaps on the corresponding rotated dyadic grid. It describes the endpoint geometry of each period.

| Class | Histories with any match | Matched scale-time rows | 1/64 | 1/128 | 1/256 | 1/512 | 1/1024 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| random | 0/30 | 0/39150 | -9.082514 | -9.927666 | -11.533431 | -12.329932 | -13.104624 |
| near_binary | 0/8 | 0/10440 | -4.081164 | -5.457221 | -6.990169 | -8.534437 | -9.118848 |
| lattice | 0/7 | 0/9135 | -0.751728 | -6.68803 | -6.69369 | -7.766777 | -9.965927 |
| dyadic | 0/3 | 0/3915 | -9.868834 | -11.376392 | -12.326682 | -12.859582 | -13.089157 |
| rational | 0/28 | 0/36540 | -8.834846 | -10.535943 | -11.000091 | -12.43315 | -13.189135 |
| stress | 0/6 | 0/7443 | -6.646651 | -7.719791 | -9.464735 | -8.534437 | -11.67305 |
| reference | 1/1 | 665/1305 | -10.417954 | -10.417413 | -10.417054 | -10.416802 | -10.416296 |

The last five columns give maximum sampled excess after removing binary-matched endpoints, in units of `1e-3`.

## Pointwise fluctuations

These pointwise maxima use every integer n at depth at least 32. In contrast to the average, the pointwise scan can include the seed configuration itself if it has the required depth. Units are `10³(Delta_s − 1/24)`.

| Class | Seeds | s=1/64 | s=1/128 | s=1/256 | s=1/512 | s=1/1024 |
| --- | --- | --- | --- | --- | --- | --- |
| random | 30 | +6.779996 | +1.571275 | -5.022363 | -8.046926 | -9.990593 |
| near_binary | 8 | +9.108709 | +7.00141 | +5.039979 | +5.509884 | +4.325333 |
| lattice | 7 | +27.705408 | +22.97952 | +16.541802 | +5.795874 | -0.495755 |
| dyadic | 3 | +5.175918 | -1.69718 | -6.131996 | -8.686293 | -10.57067 |
| rational | 28 | +8.317144 | +1.143483 | -5.283275 | -8.047744 | -9.702479 |
| stress | 6 | +24.273403 | +11.433551 | +4.151362 | +2.923761 | -3.193348 |
| reference | 1 | +0.003811 | +0.003807 | +0.0038 | +0.003785 | +0.003755 |

| s | Pooled positive pointwise excess | Excess / s | Positive excess for 32 ≤ ns ≤ 64 | Fixed-depth excess / s |
| --- | --- | --- | --- | --- |
| 1/64 | 0.0277054077 | 1.77314609 | 0.0100181436 | 0.641161188 |
| 1/128 | 0.0229795203 | 2.9413786 | 0.00747137345 | 0.956335802 |
| 1/256 | 0.0165418018 | 4.23470127 | 0.00579587442 | 1.48374385 |
| 1/512 | 0.00579587442 | 2.9674877 | 0.00579587442 | 2.9674877 |
| 1/1024 | 0.00432533341 | 4.42914141 | 0.00432533341 | 4.42914141 |

The pooled excess decreases at every octave. Its ratio to s ranges from 1.77 to 4.43. Comparing the fixed-depth column controls the change in available depths across scales.


The descriptive log–log slope of that positive envelope is 0.735. Only five scales enter this check.

## Fixed-depth scale comparison

Maxima below pool only geometric endpoints with `48 ≤ ns ≤ 64`. The two stress seeds starting after this slab at s=1/64 are omitted at every scale to keep the history set fixed. Entries are signed excesses in units of `1e-3`.

| Class | Seeds | s=1/64 | s=1/128 | s=1/256 | s=1/512 | s=1/1024 |
| --- | --- | --- | --- | --- | --- | --- |
| random | 30 | -9.709549 | -10.836861 | -12.328262 | -12.669178 | -13.384365 |
| near_binary | 8 | -9.341936 | -7.222535 | -9.464735 | -9.067709 | -9.118848 |
| lattice | 7 | -8.037009 | -8.063891 | -8.104214 | -9.511244 | -11.171911 |
| dyadic | 3 | -11.048146 | -11.959219 | -12.885672 | -13.685705 | -13.592575 |
| rational | 28 | -8.834846 | -10.535943 | -12.444157 | -13.137463 | -13.348042 |
| stress | 4 | -6.646651 | -9.546105 | -11.177911 | -13.024414 | -12.842135 |
| reference | 1 | -10.416667 | -10.416667 | -10.416667 | -10.416667 | -10.41911 |

At the common endpoint ns=64, max Dbar by class is

| Class | Seeds | s=1/64 | s=1/128 | s=1/256 | s=1/512 | s=1/1024 |
| --- | --- | --- | --- | --- | --- | --- |
| random | 30 | 0.03187997 | 0.02820316 | 0.02804206 | 0.02899749 | 0.02780928 |
| near_binary | 8 | 0.03124957 | 0.03350770 | 0.03220193 | 0.03259896 | 0.03254782 |
| lattice | 7 | 0.02809796 | 0.03054699 | 0.03055423 | 0.03055786 | 0.02847548 |
| dyadic | 3 | 0.02699741 | 0.02958603 | 0.02693921 | 0.02751972 | 0.02745738 |
| rational | 28 | 0.02864534 | 0.02933712 | 0.02848384 | 0.02837536 | 0.02784389 |
| stress | 4 | 0.03168669 | 0.03054699 | 0.02784075 | 0.02723870 | 0.02847548 |
| reference | 1 | 0.03125000 | 0.03125000 | 0.03125000 | 0.03125000 | 0.03124588 |

At the finest scale in the fixed-depth slab, class maxima range from 0.02807409 (dyadic) to 0.03254782 (near_binary), a spread of 0.00447373. The largest remains 0.00911885 below the barrier. The observed scales do not resolve an asymptotic class-independent limit.

## Binary reference and period convention

| s | Canonical bit reversal, full-period Dbar | Canonical pointwise max | Exact greedy from {0}, largest sampled Dbar |
| --- | --- | --- | --- |
| 1/64 | 0.0312500000 | 0.0416666667 | 0.0312500000 |
| 1/128 | 0.0312500000 | 0.0416666667 | 0.0312500000 |
| 1/256 | 0.0312500000 | 0.0416666667 | 0.0312500000 |
| 1/512 | 0.0312500000 | 0.0416666667 | 0.0312500000 |
| 1/1024 | 0.0312500000 | 0.0416666667 | 0.0312503704 |

The canonical check uses one complete block of p consecutive bit-reversal phases. Previous complete p-point blocks are translated spacing-s lattices and contribute zero to both centered tent fields. Thus the canonical block gives the period average at every depth. This reference attains the barrier pointwise. Under the stipulated full-period averaging convention both reference averages stay near 1/32 in this experiment.

## Finest-scale winner and later octaves

The largest dense-period average at `s ≤ 1/256` and `ns ≥ 64`, excluding the singleton reference, was `0.03709890596` for `near2_e6` at `s=1/256`, `n=131032`, `ns=511.84375`. Binary-prefix match at the endpoint was no.

The corresponding geometric-grid winner was `lattice48` at `s=1/256`, `n=17484`, with average `0.03497297708`.
Winner seed coordinates are `[0,0.500001]`.

The strongest dense candidate with an unmatched endpoint was `near2_e6` at `s=1/256`, `n=131032`, with average `0.03709890596`. This comparison checks one dense maximum per seed and scale. The strongest unmatched geometric sample was `lattice48` with average `0.03497297708`.

Distances below are in units of each candidate grid spacing. The requested dyadic grid has denominator 131,072.

| Grid | Median | RMS | p95 | Max |
| --- | --- | --- | --- | --- |
| Unshifted dyadic | 0.100983 | 0.156924 | 0.341961 | 0.49997 |
| Best rotated dyadic | 0.0442142 | 0.143056 | 0.320323 | 0.499977 |
| Best rotated uniform n-grid | 0.249224 | 0.28816 | 0.47457 | 0.499985 |

The rotated dyadic nearest-site assignment occupies 129,799 of 131,072 sites for 131,032 points.

| Cell width | Mean | Min | Max | Std | Occupancy histogram (points:cells) |
| --- | --- | --- | --- | --- | --- |
| 1/128 | 1023.7 | 1023 | 1024 | 0.463512 | 1023:40, 1024:88 |
| 1/256 | 511.84 | 511 | 513 | 0.373696 | 511:41, 512:214, 513:1 |
| 1/512 | 255.92 | 255 | 257 | 0.282549 | 255:42, 256:468, 257:2 |

Nearest-neighbour gaps in units of the mean spacing, from min through p10, median, p90 and max, were 0.503103, 0.771413, 0.996527, 1.22619, 2.15893.

The original seed itself has at least one pair offset incompatible with the dyadic grid at the panel’s finest endpoint tolerance.

Later checkpoints use direct tent integration at every state in each period. The selected continuation reached `n=524128` in 296.92 s.

| n | s | ns | Dbar | Endpoint Delta | Max Delta in period | Dbar excess |
| --- | --- | --- | --- | --- | --- | --- |
| 131032 | 1/256 | 511.84375 | 0.0370989059 | 0.0259241097 | 0.0461805812 | -0.0045677607 |
| 262064 | 1/256 | 1023.6875 | 0.0326697762 | 0.0422384757 | 0.0442904571 | -0.0089968904 |
| 524128 | 1/256 | 2047.375 | 0.0271733251 | 0.0276444499 | 0.0307710981 | -0.014493342 |
| 262064 | 1/512 | 511.84375 | 0.0346802665 | 0.0249562768 | 0.0434166009 | -0.0069864001 |
| 524128 | 1/1024 | 511.84375 | 0.0288545052 | 0.0245822148 | 0.0321229630 | -0.012812161 |

| n interval | Geometric samples | Max Dbar | Mean Dbar |
| --- | --- | --- | --- |
| [131032,262064) | 65 | 0.034676498 | 0.027133463 |
| [262064,524128] | 66 | 0.031021644 | 0.027142950 |

## Numerical checks and reproduction

The cubic insertion sums agreed with direct piecewise-linear detail checks to 2.83e-10. All 5,439,488 saved base coordinates were preserved on continuation. Period averages on their common grid differed by at most 5.49e-12. The six stress prefixes reproduced all 2,054 saved lya1 choices.

The largest dense-period average over all requested classes and scales was 0.04233949190 at `lattice48`, `s=1/64`, `n=105492`, and `ns=1648.31`. This value was checked by direct integration over all 64 states of the period.

Direct integration of all states in four additional test periods agreed to 9.89e-13 with the rolling calculation.

The simulator is `lya3_trace.cpp` (C++17 `-O3`). It retains the lya1 greedy tie rule at `1e-9` absolute potential and uses the lya1 knot sweep as an independent check. `lya3_verify.cpp` recomputes period averages from original tent integrals. The seed and rollout scripts are `lya3_run.py` and `lya3_continue.py`. The driver fixes the random generator seed at 20261130. The manifest records all coordinates. Rational seeds include every coprime numerator for the five named denominators. The three dyadic examples are included verbatim. The ordinary singleton run is a separate reference.

All numerical runs used `nice -n 19`, with at most two single-threaded calculations concurrent and a 550-second timeout per rollout.

| Horizon/job | Histories | Median wall (s) | Max wall (s) |
| --- | --- | --- | --- |
| Base 2^16 | 83 | 5.02 | 5.17 |
| Continue to 2^17 | 83 | 16.38 | 23.62 |

Report generation and direct validation took 9.40 s.
