# Greedy discrepancy sequences

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/KoksalBerkay/bounded-integrated-discrepancy.svg)](https://pragyaangaur.dev/paperlane/lean/KoksalBerkay/bounded-integrated-discrepancy.html)

Research papers, Lean 4 proofs, and reproducibility materials for greedy
point sequences on the interval and circle.

**Köksal Berkay Denktaş** · [ORCID](https://orcid.org/0009-0008-9261-1007)

## Bernoulli energy on the circle

The greedy rule adds a point where the potential of the points already
chosen is smallest. For the second Bernoulli kernel, Paper 3 proves
$E_n=O(\log n)$, bounded potential, and $O(\log n)$ unnormalized arc
discrepancy. These bounds hold from every finite starting list and for
every choice among tied minimizers. The energy and potential bounds
answer the [Brown–Steinerberger questions](https://doi.org/10.1016/j.jco.2020.101485)
for this kernel.

The supplement gives the exact one-point energy formula and a sublinear
bound for the product kernel on the two-dimensional torus. The sharp
energy coefficient for arbitrary starts and a polylogarithmic torus
bound remain open.

[arXiv:2612.03754](https://arxiv.org/abs/2612.03754) ·
[Zenodo (article, supplement, archive)](https://doi.org/10.5281/zenodo.24678609) ·
[Article source](paper3/main.tex) · [Supplement source](paper3/supplement.tex) ·
[Build and reproduction instructions](paper3/README.md)

## Earlier papers on the interval

| Paper | Main result | Files |
| --- | --- | --- |
| *Bounded integrated discrepancy of greedy L² sequences, with a Lean formalization* | The integrated count error lies in $[-2/3,1/2]$ for the greedy rule from the empty start. | [Paper 1 source](paper/note.tex) · [Zenodo](https://doi.org/10.5281/zenodo.24542921) |
| *Greedy L² sequences have logarithmic star discrepancy, with a Lean formalization* | The unnormalized star discrepancy is at most $\lceil\log_2 n\rceil+3$ from the empty start, proving the logarithmic order in Kritzinger's conjecture. | [Paper 2 source](paper2/note.tex) · [Zenodo](https://doi.org/10.5281/zenodo.24556273) |

## Verify the Lean proofs

With [Elan](https://github.com/leanprover/elan) installed, run from the
repository root:

~~~sh
cd lean
lake exe cache get
./check.sh
~~~

The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json)
pin Lean and Mathlib. `check.sh` builds the library and checks the axiom
dependencies of the declarations listed in [AxiomAudit.lean](lean/AxiomAudit.lean).
Paper 3's supplement maps its results to the corresponding declarations.

## Reproduce the computations

- **Interval sequences.** [Data and regeneration instructions](data/README.md).
- **Circle scans.** [Energy and discrepancy](notes/const_report.md) and
  [scale diagnostics](notes/scale_diagnostics.md).
- **Torus paths.** [Finite certificates and reproduction commands](notes/hd6_report.md).

The experiment reports identify which results come from floating-point
runs and which finite torus paths were certified by integer arithmetic.
See the [Paper 3 instructions](paper3/README.md) for the bulk inputs and
recorded tables in `reproducibility.tar.gz`.

## License

The code and data are under the [Apache License 2.0](LICENSE). The texts of
[Paper 1](paper/LICENSE.md), [Paper 2](paper2/LICENSE.md) and
[Paper 3](paper3/LICENSE.md) are under CC BY 4.0.
