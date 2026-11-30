# Paper 3 submission files

The article proves logarithmic energy growth, bounded potential, and logarithmic
arc discrepancy for the Bernoulli kernel from every finite starting list.
The supplement gives quantitative refinements, the one-point formula, conditional
results on the conjectured sharp coefficient, torus proofs, and numerical results.

## Journal submission package

`journal-submission.zip` contains the article PDF, the mathematical supplement,
an editable LaTeX source archive for the article, and the reproducibility
archive. The archive includes the supplement's LaTeX sources and the research
materials. For submission, use the files inside the package as separate attachments.

## Build the PDFs

Run both builds from this directory.

    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error supplement.tex
    pdflatex -halt-on-error supplement.tex

The supplement reads the article's auxiliary file for theorem and equation
numbers. Keep both PDFs together for the links from the supplement.

## Check the formalisation

The Lean library contains the declarations listed in the supplement
and their dependencies, together with the formalizations of the earlier
papers. The Lean and Mathlib versions are pinned by `lean/lean-toolchain`
and `lean/lake-manifest.json`.
With Elan available, run these commands from the repository or snapshot root.

    cd lean
    lake exe cache get
    lake build
    lake env lean AxiomAudit.lean

The lead result uses `Circle.b2_energy_log` in `EnergyLog.lean`,
`Circle.circle_pot_bounded` in `Circle.lean`, and
`Circle.b2_arc_discrepancy_chain` in `ChainDisc.lean`. These statements
quantify over any initial list and every choice of greedy minimiser.
The audit checks their axiom dependencies. The supplement lists the
declarations supporting the other results. The bound of \(1/18\) on the
arbitrary-start limit superior remains conjectural.

## Verify the numerical materials

The accompanying archive contains the recorded inputs, source files, and result
tables for the experiments discussed in the supplement. See
`notes/const_regimes.md` and `notes/const_report.md` for the circle scans. See `notes/scale_diagnostics.md` for the joint-scale
and cell-state checks. Their
regeneration scripts use Python 3, NumPy, a C++17 compiler, and GNU
`timeout` for the longer runs. The archive includes the seed manifest
and the saved paths needed to check the joint-scale results. The
cell-state driver regenerates its large binary arrays from the seed manifest.
The archive supplies the bulk trajectory files and scale tables.

For the torus certificates, `notes/hd5_report.md` and `notes/hd6_report.md`
give the compiler commands and verification steps. The archive includes the
guide coordinates, isolating boxes, cover counts, and energy numerators.
Replay commands can overwrite recorded tables. Run them in a separate
extracted copy to preserve the originals.

From the extracted archive root, verify the recorded files with
`sha256sum -c MANIFEST.sha256` on Linux or
`shasum -a 256 -c MANIFEST.sha256` on macOS.
