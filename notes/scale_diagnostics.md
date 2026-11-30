# Scale diagnostics for the circle experiments

The supplementary article uses the following numerical checks.

- The [period-average report](../experiments/q1b_m2/lya3_report.md)
  describes the simulations and their seed classes. Start replay from
  the [saved seed manifest](../experiments/q1b_m2/lya3_manifest.csv).
- The [matched-scale report](../experiments/q1b_m2/lya5_report.md)
  records the uncovered scale peaks. The reproducibility archive also
  contains the matching trajectories and full output tables.
- The [cell-state report](../experiments/q1b_m2/lya6_report.md) gives
  the regression setup and the saved coefficient tables.

The cross-scale check used \(8192\le n\le32768\). At the five widths
\(2^{-5},\dots,2^{-9}\), the observed temporal standard deviations in
the reported nonaligned run were \(0.0061,0.0044,0.0031,0.0023,0.0015\).
The binary reference stayed near \(0.015\).
[Cross-scale script](../experiments/q1b_m2/cross_scale_sync_checks.py)

The spatial check measures correlations between cell averages of the
squared tent-count error. For the tested nonaligned pair and triple,
the magnitudes at cell separations of at least two were at most \(0.02\)
at widths \(1/128\) and \(1/256\).
[Spatial script](../experiments/q1b_m2/spatial_mixing_checks.py)

The checks describe a finite set of simulated prefixes. The uniform
scale estimates in the conditional proof remain open.
