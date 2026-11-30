# Certified torus paths through 4096 points

### Three exact paths through 4096

The singleton uses the exact hd5 path, which has the same energy for every tie choice through 4096. The new experiments use two dyadic five-point seeds with distinct projections. The clustered seed has coordinates \((31,45),(33,46),(34,50),(37,47),(39,52)\) divided by 512. The second seed is a fixed, dispersed five-point list given exactly in the seed file. The full-torus searches supplied proposals. The integer local and global verifiers certified the insertions, with a unique global minimizer at all 4,091 postseed steps of each five-point path. The clustered and dispersed covers checked 126,796,552 and 126,745,300 squares, respectively. The exported fixed-point coordinates approximate the exact roots, and the rational energy sums include an absolute error bound \(4n^2/2^{50}\le 5.97\cdot10^{-8}\) at the tested sizes. [Singleton certificate](hd5_report.md#c-computation-and-data) · [Clustered seed](../experiments/hd6_cluster5.seed) · [Dispersed seed](../experiments/hd6_generic5.seed) · [Certificate proof](hd6_proofs.md#5-integer-certificates-for-the-two-five-point-seeds)

Here \(\log\) is natural. Each block mean averages \(E_j/(\log j)^2\) over every prefix \(j\in[u,v)\). In the final block the maximum at growth prefixes uses \(E_{j+1}>E_j\). The energy enclosures settle the sign of every increment used in that column. [Singleton energies](../experiments/hd6_origin.energy.csv) · [Clustered energies](../experiments/hd6_cluster5.energy.csv) · [Dispersed energies](../experiments/hd6_generic5.energy.csv)

| Seed | Mean on \([256,512)\) | Mean on \([512,1024)\) | Mean on \([1024,2048)\) | Mean on \([2048,4096)\) | Final-block range | Final-block growth maximum |
|---|---:|---:|---:|---:|---:|---:|
| Singleton | 0.03851 | 0.04106 | 0.04192 | 0.04526 | 0.03964–0.04834 | 0.04765 |
| Clustered five | 0.04648 | 0.04556 | 0.04779 | 0.05014 | 0.04731–0.05310 | 0.05282 |
| Dispersed five | 0.04604 | 0.04521 | 0.04679 | 0.04960 | 0.04598–0.05323 | 0.05283 |

| Seed | \(E_{4096}\) | Mean \(E_j\) on \([m,4096)\) | \(E_{4096}/(\log 4096)^2\) |
|---|---:|---:|---:|
| Singleton | 3.064828 | 2.383997 | 0.04430 |
| Clustered five | 3.589199 | 2.694691 | 0.05188 |
| Dispersed five | 3.557295 | 2.636286 | 0.05142 |

Each final block mean of the normalized energy exceeds its preceding block mean. The singleton remains lower than the two five-point paths over these blocks. The finite range permits a slowly changing normalized ratio and gives no asymptotic fit.

### Reproduction

The saved guide inputs can be checked with Python 3 and a C++17 compiler with 128-bit integers. NumPy is needed only for the numerical diagnostics. From the repository root, the following commands isolate the roots again, run the global covers, and regenerate the energy numerators of the two five-point paths. A row with numerator \(a\) represents the interval centered at \(a/(9\cdot 2^{50})\) with half-width \(4n^2/2^{50}\).

~~~sh
clang++ -O3 -Wall -Wextra -std=c++17 experiments/hd6_search.cpp -o experiments/hd6_search
for seed in cluster5 generic5; do
  stem="experiments/hd6_$seed"
  python3 -B experiments/hd6_isolate.py "$stem.seed" "$stem.guide" > "$stem.roots"
  ./experiments/hd6_search verify < "$stem.roots" > "$stem.cover"
  cut -d' ' -f1,2 "$stem.roots" | ./experiments/hd6_search energy > "$stem.energy.csv"
done
~~~

Use the existing singleton root table with its certified internal offsets. The commands below regenerate the singleton rational numerators.

~~~sh
python3 -B - <<'PY' | ./experiments/hd6_search energy > experiments/hd6_origin.energy.csv
import sys
sys.path.insert(0, 'experiments')
from hd6_probe import points_from_roots
m, points = points_from_roots('experiments/hd5_check4096.txt')
print(m, len(points))
for x, y in points:
    print(x, y)
PY
~~~
