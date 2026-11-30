# One-point torus certificates

The [ninth-point proof](hd5_proofs.md#2-every-ninth-point-is-irrational-relative-to-the-seed) and the [finite certificate](hd5_proofs.md#4-the-rational-certificates-through-4096-points) give the exact arguments used in this report.

## C. Computation and data

The run starts from \((0,0)\) with internal offsets in the order indexed by \(0,4,2,6,1,5,3,7\) in \(H\). A floating-point search supplied candidate box centers. The Python verifier then isolated each leader as the unique stationary root of its exact cell polynomial using rational bounds on earlier leaders. The C++ verifier covered the quotient with rational squares and either excluded each square by a lower bound or placed it inside a cell with a certified minimizer. It also checked the transverse shift against every tied minimum. All 511 covers finished, visiting 7,706,524 squares in total. The largest individual cover visited 43,448 squares for the leader at point 4033. [Floating-point guide](../experiments/hd5_path4096.csv) · [Global cover counts](../experiments/hd5_cover4096.csv)

The exact sequence of 4096 points is encoded by the 512 rows in the isolating-box table. The header gives the grid denominator exponent and row count. Each row contains the two center numerators, the half-width for the verified smooth cell in grid units, and the reflection flag. The seed is zero exactly. Each later leader is the unique root within coordinate radius \(2^{-50}\) of its stored center, with the earlier leaders interpreted as exact roots. The other seven points in the block are obtained by adding the rational offsets. This representation is needed because rational coordinates already fail at point nine. The floating-point CSV is a readable guide to that path. [Exact isolating boxes](../experiments/hd5_check4096.txt) · [Definition and error checks](hd5_proofs.md#a-unique-algebraic-root-in-each-box)

The first twelve canonical blocks lie on the four lines \(x+y\in\frac14\mathbb Z\). The certified leader at point 97 is near \((0.05045014,0.04252775)\) in the quotient rectangle, so its coordinate sum is separated from the nearest quarter by more than \(0.09\). This breaks the reflection symmetry used for the earlier covers. At every later leader the certificate uses a single minimum coset and its translations by \(H\).

The energies below are rounded from integer bounds. The maximum pre-display absolute error in the table is \(4n^2/2^{50}\le 5.97\cdot10^{-8}\). A bin-label pair records independent cyclic offsets in the sorted projections that give unit occupancy for every dyadic split. Counts are pairs of offsets, even when different offsets describe equivalent translates. The eight-point set in this orientation is a linear digital net. At 16 points, the translation \((1/32,7/32)\) gives a net. For \(n\ge256\) in this table, the projected spread already exceeds one bin width in both coordinates, so no offsets are feasible. [Exact integer diagnostics](../experiments/hd5_diagnostics4096.csv)

| \(n\) | \(E_n\) | Canonical set is a \((0,\log_2 n,2)\)-net | Translated bin-label pairs |
|---:|---:|:---:|---:|
| 1 | 0.138889 | yes | 1 |
| 2 | 0.180556 | yes | 4 |
| 4 | 0.253472 | no | 8 |
| 8 | 0.271701 | yes | 32 |
| 16 | 0.366488 | no | 32 |
| 32 | 0.480323 | no | 0 |
| 64 | 0.711105 | no | 0 |
| 128 | 0.872529 | no | 0 |
| 256 | 1.176699 | no | 0 |
| 512 | 1.415652 | no | 0 |
| 1024 | 1.918057 | no | 0 |
| 2048 | 2.404176 | no | 0 |
| 4096 | 3.064828 | no | 0 |

The energies at 64 and 1024 agree to the reported precision with the earlier unconstrained continuum run. The exact block calculation resolves which ties matter in those runs. The finite range gives no asymptotic fit used in the proofs. [Earlier continuum data](../experiments/hd2_continuum1024.csv)

To reproduce the certificate from the repository root, use Python 3 and a C++17 compiler with 128-bit integers. NumPy is only needed to regenerate the floating-point guide.

~~~sh
python3 -B experiments/hd5_isolate.py experiments/hd5_path4096.csv > experiments/hd5_recheck_centers.txt
cmp experiments/hd5_recheck_centers.txt experiments/hd5_check4096.txt
clang++ -Wall -Wextra -O3 -std=c++17 experiments/hd5_global.cpp -o experiments/hd5_global
./experiments/hd5_global < experiments/hd5_recheck_centers.txt > experiments/hd5_recheck_cover.csv
cmp experiments/hd5_recheck_cover.csv experiments/hd5_cover4096.csv
python3 -B experiments/hd5_diagnostics.py experiments/hd5_recheck_centers.txt > experiments/hd5_recheck_diagnostics.csv
cmp experiments/hd5_recheck_diagnostics.csv experiments/hd5_diagnostics4096.csv
~~~

The optional guide search can be rerun with the command below. Floating-point tie choices can depend on the numerical environment. The saved guide gives the fixed path used by the certificate.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/hd5_run.py > experiments/hd5_new_guide.csv
~~~
