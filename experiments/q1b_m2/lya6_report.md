# Empirical cell-state regressions for B2 greedy

The panel contains six random 2–4 point seeds from the reproducible LYA3 draw, the specified three-point seed, the canonical bit-reversal orbit, and the seed {0, 0.500001}. Every trajectory reaches n=65,536. States span [8192,65536], with four spatial shifts 0, s/4, s/2, 3s/4. The primary fit pools four staggered period grids with starting times offset by 0, P/4, P/2, and 3P/4. Each grid samples every P steps. The aligned check uses only the first grid. All lagged endpoints lie in the stated interval.

Models fit Δc or Δd with a separate intercept per history. The full model includes the own state, both neighbours at each of distances 1 and 2, and the trajectory-centered V_s. Raw and centered V_s are equivalent with these intercepts. The discrete Laplacian is an exact linear combination of the own and first two neighbour columns. The Lap-only fit adds it to the own state, while the full model uses the identifiable raw neighbour basis. Its equivalent Laplacian coefficient is β_left1 + β_right1, recorded in the CSV. Partial R² is the reduction in residual variance divided by the smaller model’s residual variance.

Both cell states sum to zero at each time and phase, as do their increments. The global V_s regressor is common to every cell, so its additive coefficient is zero in exact arithmetic on this balanced panel. Dependence on V_s through interactions with the local state is outside this fit.

Spatial residual correlations are pooled on the periodic cell grid, through lag M/2. Temporal correlations compare the same phase and cell at lags P and 2P. The correlations use the full-model residuals and no per-time spatial recentering. Pooled observations share trajectory, cell, or time information. The seed ranges below describe variability across histories.

## Tent-weighted state c

| Cohort | s | Lag | λ own | Full own | Left 1 | Right 1 | Left 2 | Right 2 | V_s | Lap-only coeff. | Lap-only partial R² |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| generic | 1/128 | P/4 | 0.75362 | -0.81261 | -0.15043 | -0.15127 | 0.03059 | 0.029306 | -1.9278e-13 | -0.3271 | 0.043776 |
| generic | 1/128 | P | 1.0029 | -1.0027 | 0.0018931 | 0.0021478 | -0.0037351 | -0.001655 | -3.2533e-16 | 0.0063267 | 1.5383e-05 |
| generic | 1/128 | 2P | 0.99846 | -0.99874 | -0.0010748 | -0.00026753 | 0.00024462 | -0.00014084 | 2.2192e-14 | -0.0013863 | 7.3858e-07 |
| generic | 1/256 | P/4 | 0.75117 | -0.80989 | -0.15103 | -0.15112 | 0.027765 | 0.027756 | -2.1282e-13 | -0.32538 | 0.043499 |
| generic | 1/256 | P | 1.0011 | -1.0012 | 0.002556 | 0.0010646 | -0.0038462 | -0.0026193 | -1.2977e-13 | 0.0063269 | 1.5428e-05 |
| generic | 1/256 | 2P | 0.99919 | -0.99948 | -0.00071393 | -0.00063932 | -0.00022732 | 0.0003073 | 5.4349e-14 | -0.0013867 | 7.4111e-07 |
| binary | 1/128 | P/4 | 0.71429 | -0.52381 | 0.14286 | 0.14286 | 0.2381 | 0.2381 | 1.2741e-19 | -0.66667 | 0.11852 |
| binary | 1/128 | P | 0.61378 | -0.42522 | 0.2503 | 0.21947 | -0.044551 | -0.044551 | 7.7871e-20 | 0.64797 | 0.12084 |
| binary | 1/128 | 2P | 0.1983 | -0.13674 | 0.082034 | 0.075575 | -0.02087 | -0.02087 | 2.1857e-21 | 0.24109 | 0.039835 |
| binary | 1/256 | P/4 | 0.71432 | -0.52381 | 0.14286 | 0.14286 | 0.2381 | 0.2381 | 5.4528e-20 | -0.66667 | 0.11851 |
| binary | 1/256 | P | 0.61185 | -0.4239 | 0.25085 | 0.21766 | -0.044611 | -0.044611 | -5.7767e-20 | 0.64695 | 0.12066 |
| binary | 1/256 | 2P | 0.19647 | -0.1355 | 0.082845 | 0.073362 | -0.020706 | -0.020706 | -9.9096e-21 | 0.23903 | 0.039464 |
| near-binary | 1/128 | P/4 | 0.72526 | -0.8178 | -0.1548 | -0.15358 | 0.083278 | 0.078533 | -5.0806e-14 | -0.53479 | 0.089211 |
| near-binary | 1/128 | P | 0.70426 | -0.79778 | -0.073065 | -0.052381 | -0.17049 | -0.15596 | -8.3185e-14 | 0.33227 | 0.034865 |
| near-binary | 1/128 | 2P | 0.44703 | -0.59195 | -0.14833 | -0.14103 | -0.12603 | -0.12879 | -6.9368e-14 | 0.068787 | 0.0019624 |
| near-binary | 1/256 | P/4 | 0.72346 | -0.82063 | -0.15915 | -0.15915 | 0.078261 | 0.077812 | -2.1325e-15 | -0.53601 | 0.089911 |
| near-binary | 1/256 | P | 0.75675 | -0.83264 | -0.059111 | -0.028416 | -0.15459 | -0.14966 | 5.9634e-15 | 0.33832 | 0.035118 |
| near-binary | 1/256 | 2P | 0.47898 | -0.61734 | -0.1363 | -0.1476 | -0.10906 | -0.11535 | 5.3909e-15 | 0.031465 | 0.00039174 |

| Cohort | s | Lag | R² full | Neighbour partial R² | Neighbour partial R² given V | V partial R² given neighbours | Residual var. | Space ρ₁ | ρ₂ | ρ₄ | Time ρP | ρ2P | Largest abs(ρ) at lag ≥2 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| generic | 1/128 | P/4 | 0.40504 | 0.045309 | 0.045309 | 2.1615e-16 | 0.064204 | -0.15597 | -0.18972 | -0.023299 | -0.0029331 | 0.0011139 | -0.18972 @ 2 |
| generic | 1/128 | P | 0.50147 | 2.9192e-05 | 2.9192e-05 | -1.9384e-16 | 0.071595 | -0.22182 | -0.13298 | -0.024506 | 3.8543e-06 | 0.0015688 | -0.13298 @ 2 |
| generic | 1/128 | 2P | 0.49922 | 1.2432e-06 | 1.2432e-06 | 0 | 0.0716 | -0.22185 | -0.13296 | -0.024481 | -0.0028852 | 8.9435e-05 | -0.13296 @ 2 |
| generic | 1/256 | P/4 | 0.40357 | 0.044822 | 0.044822 | -2.1525e-16 | 0.064473 | -0.15269 | -0.18938 | -0.023297 | -0.0011437 | 0.00016905 | -0.18938 @ 2 |
| generic | 1/256 | P | 0.50057 | 3.4602e-05 | 3.4602e-05 | 0 | 0.071952 | -0.21891 | -0.13321 | -0.024415 | 8.1894e-05 | 0.00071613 | -0.13321 @ 2 |
| generic | 1/256 | 2P | 0.49957 | 8.8628e-07 | 8.8628e-07 | -1.9287e-16 | 0.071955 | -0.21895 | -0.13317 | -0.024334 | -0.00091787 | -0.00011927 | -0.13317 @ 2 |
| binary | 1/128 | P/4 | 0.43334 | 0.11852 | 0.11852 | 0 | 0.059026 | -0.29411 | -0.41178 | 1 | 0.47333 | 0.8341 | 1 @ 4 |
| binary | 1/128 | P | 0.39109 | 0.12148 | 0.12148 | 0 | 0.054464 | -0.57314 | 0.14629 | 1 | -0.24139 | 0.71042 | 1 @ 4 |
| binary | 1/128 | 2P | 0.13508 | 0.039902 | 0.039902 | 0 | 0.024992 | -0.69854 | 0.39707 | 1 | 0.047935 | -0.60993 | 1 @ 4 |
| binary | 1/256 | P/4 | 0.43334 | 0.11851 | 0.11851 | 0 | 0.059021 | -0.29408 | -0.41184 | 1 | 0.4751 | 0.8356 | 1 @ 4 |
| binary | 1/256 | P | 0.39017 | 0.1214 | 0.1214 | 0 | 0.054333 | -0.57396 | 0.14793 | 1 | -0.24278 | 0.71278 | 1 @ 4 |
| binary | 1/256 | 2P | 0.13392 | 0.039609 | 0.039609 | 0 | 0.02478 | -0.69894 | 0.39787 | 1 | 0.047146 | -0.61286 | 1 @ 4 |
| near-binary | 1/128 | P/4 | 0.42456 | 0.09717 | 0.09717 | -1.147e-16 | 0.060497 | -0.25673 | -0.35003 | 0.71101 | 0.34599 | 0.56267 | 0.71972 @ 64 |
| near-binary | 1/128 | P | 0.39607 | 0.067826 | 0.067826 | -1.1261e-16 | 0.061621 | -0.4451 | 0.019487 | 0.65549 | -0.13468 | 0.42564 | 0.65988 @ 64 |
| near-binary | 1/128 | 2P | 0.24533 | 0.028063 | 0.028063 | -2.8393e-16 | 0.048877 | -0.44232 | 0.03691 | 0.49439 | 0.068933 | -0.25002 | 0.50389 @ 64 |
| near-binary | 1/256 | P/4 | 0.42385 | 0.097336 | 0.097336 | -2.2918e-16 | 0.060555 | -0.25598 | -0.34912 | 0.7091 | 0.29505 | 0.52614 | 0.71982 @ 128 |
| near-binary | 1/256 | P | 0.41768 | 0.063218 | 0.063218 | 2.1698e-16 | 0.063958 | -0.42768 | -0.017812 | 0.67036 | -0.10582 | 0.41633 | 0.67766 @ 128 |
| near-binary | 1/256 | 2P | 0.25448 | 0.019697 | 0.019697 | 0 | 0.051832 | -0.4166 | -0.01999 | 0.52933 | 0.057378 | -0.15237 | 0.54671 @ 128 |

## Plain count deviation d

| Cohort | s | Lag | λ own | Full own | Left 1 | Right 1 | Left 2 | Right 2 | V_s | Lap-only coeff. | Lap-only partial R² |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| generic | 1/128 | P/4 | 0.1767 | -0.25915 | -0.087197 | -0.087337 | -0.021041 | -0.021152 | -4.5444e-16 | -0.13722 | 0.016026 |
| generic | 1/128 | P | 0.33043 | -0.38252 | -0.055269 | -0.054829 | -0.017775 | -0.016765 | -8.247e-19 | -0.079556 | 0.0031442 |
| generic | 1/128 | 2P | 0.39538 | -0.44404 | -0.051797 | -0.051118 | -0.014829 | -0.01439 | 8.8128e-18 | -0.077077 | 0.0025645 |
| generic | 1/256 | P/4 | 0.1897 | -0.27669 | -0.092616 | -0.092735 | -0.02322 | -0.022823 | -6.2443e-16 | -0.145 | 0.016896 |
| generic | 1/256 | P | 0.35464 | -0.40893 | -0.057419 | -0.057989 | -0.019511 | -0.018528 | 2.6236e-17 | -0.082071 | 0.0031827 |
| generic | 1/256 | 2P | 0.42446 | -0.47509 | -0.053694 | -0.054 | -0.016922 | -0.016002 | -1.6489e-17 | -0.078838 | 0.0025595 |
| binary | 1/128 | P/4 | 0.6 | -0.52381 | 0.14286 | 0.14286 | 0.2381 | 0.2381 | -8.0534e-20 | -0.66667 | 0.12698 |
| binary | 1/128 | P | 0.79911 | -0.49944 | 0.25056 | 0.24888 | -8.8295e-17 | -8.8295e-17 | 5.0641e-18 | 0.49944 | 0.062384 |
| binary | 1/128 | 2P | 0.4 | -0.25 | 0.12556 | 0.12444 | 3.495e-17 | 3.495e-17 | -4.0937e-20 | 0.25 | 0.023437 |
| binary | 1/256 | P/4 | 0.6 | -0.52381 | 0.14286 | 0.14286 | 0.2381 | 0.2381 | 8.1998e-21 | -0.66667 | 0.12698 |
| binary | 1/256 | P | 0.79821 | -0.49888 | 0.25112 | 0.24776 | 4.8487e-17 | 4.8487e-17 | 0 | 0.49888 | 0.062267 |
| binary | 1/256 | 2P | 0.4 | -0.25 | 0.12613 | 0.12387 | -2.8105e-17 | -2.8105e-17 | 0 | 0.25 | 0.023438 |
| near-binary | 1/128 | P/4 | 0.41221 | -0.51662 | -0.088692 | -0.087837 | 0.060131 | 0.058074 | 1.0917e-18 | -0.34209 | 0.046897 |
| near-binary | 1/128 | P | 0.59538 | -0.62288 | -0.045085 | -0.043553 | -0.1101 | -0.10853 | 1.9711e-19 | 0.21788 | 0.014881 |
| near-binary | 1/128 | 2P | 0.46379 | -0.51228 | -0.057662 | -0.054917 | -0.061915 | -0.064626 | -1.0229e-19 | 0.065077 | 0.0015551 |
| near-binary | 1/256 | P/4 | 0.43481 | -0.53315 | -0.082559 | -0.082723 | 0.065002 | 0.064338 | 4.9226e-18 | -0.34695 | 0.047246 |
| near-binary | 1/256 | P | 0.65513 | -0.6654 | -0.030133 | -0.024865 | -0.10576 | -0.10596 | 5.0529e-19 | 0.24287 | 0.017868 |
| near-binary | 1/256 | 2P | 0.54422 | -0.58114 | -0.042967 | -0.048977 | -0.062536 | -0.067036 | 8.5129e-20 | 0.09085 | 0.0027702 |

| Cohort | s | Lag | R² full | Neighbour partial R² | Neighbour partial R² given V | V partial R² given neighbours | Residual var. | Space ρ₁ | ρ₂ | ρ₄ | Time ρP | ρ2P | Largest abs(ρ) at lag ≥2 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| generic | 1/128 | P/4 | 0.10435 | 0.017584 | 0.017584 | 0 | 0.16941 | -0.28915 | -0.12456 | -0.011182 | 0.058231 | 0.062115 | -0.12456 @ 2 |
| generic | 1/128 | P | 0.16823 | 0.0037545 | 0.0037545 | 0 | 0.29428 | -0.42077 | -0.033853 | -0.0087928 | -0.18645 | 0.089685 | -0.033853 @ 2 |
| generic | 1/128 | 2P | 0.1998 | 0.0029439 | 0.0029439 | 0 | 0.33889 | -0.43261 | -0.030242 | -0.0075943 | 0.26604 | -0.16023 | -0.030242 @ 2 |
| generic | 1/256 | P/4 | 0.1117 | 0.018666 | 0.018666 | 0 | 0.16812 | -0.28918 | -0.12327 | -0.010815 | 0.061724 | 0.062115 | -0.12327 @ 2 |
| generic | 1/256 | P | 0.18033 | 0.0038944 | 0.0038944 | 0 | 0.29016 | -0.41954 | -0.034829 | -0.0070186 | -0.17247 | 0.093729 | -0.034829 @ 2 |
| generic | 1/256 | 2P | 0.2142 | 0.0030241 | 0.0030241 | 0 | 0.33316 | -0.43138 | -0.031152 | -0.0057509 | 0.27163 | -0.14541 | -0.031152 @ 2 |
| binary | 1/128 | P/4 | 0.38889 | 0.12698 | 0.12698 | 0 | 0.11458 | -0.45455 | -0.090909 | 1 | 0.27354 | 0.63636 | 1 @ 4 |
| binary | 1/128 | P | 0.43701 | 0.062385 | 0.062385 | 0 | 0.14051 | -0.66683 | 0.33367 | 1 | -0.11151 | 0.52772 | 1 @ 4 |
| binary | 1/128 | 2P | 0.21875 | 0.023438 | 0.023438 | 0 | 0.097601 | -0.72 | 0.44 | 1 | 0.02 | -0.57 | 1 @ 4 |
| binary | 1/256 | P/4 | 0.38889 | 0.12698 | 0.12698 | 0 | 0.11458 | -0.45455 | -0.090909 | 1 | 0.27436 | 0.63636 | 1 @ 4 |
| binary | 1/256 | P | 0.43652 | 0.062272 | 0.062272 | 0 | 0.1404 | -0.667 | 0.334 | 1 | -0.11191 | 0.52765 | 1 @ 4 |
| binary | 1/256 | 2P | 0.21875 | 0.023441 | 0.023441 | 0 | 0.097546 | -0.72 | 0.44 | 1 | 0.019998 | -0.57 | 1 @ 4 |
| near-binary | 1/128 | P/4 | 0.24719 | 0.051748 | 0.051748 | 0 | 0.14145 | -0.37873 | -0.15735 | 0.64417 | 0.29179 | 0.47575 | 0.65188 @ 64 |
| near-binary | 1/128 | P | 0.3172 | 0.027838 | 0.027838 | 0 | 0.18533 | -0.57993 | 0.20538 | 0.57252 | -0.16291 | 0.36896 | 0.58223 @ 64 |
| near-binary | 1/128 | 2P | 0.2367 | 0.0066392 | 0.0066392 | 0 | 0.16152 | -0.56056 | 0.17096 | 0.46848 | 0.16592 | -0.17461 | 0.48138 @ 64 |
| near-binary | 1/256 | P/4 | 0.25875 | 0.052826 | 0.052826 | -1.9928e-16 | 0.13928 | -0.37962 | -0.15238 | 0.64625 | 0.25317 | 0.40366 | 0.65522 @ 128 |
| near-binary | 1/256 | P | 0.34727 | 0.029395 | 0.029395 | 3.0038e-16 | 0.1848 | -0.57019 | 0.18642 | 0.58082 | -0.11839 | 0.31205 | 0.59602 @ 128 |
| near-binary | 1/256 | 2P | 0.27703 | 0.0075493 | 0.0075493 | 0 | 0.17023 | -0.55533 | 0.16158 | 0.51228 | 0.15812 | -0.080279 | 0.53133 @ 128 |

## Generic tent-state sensitivity

| s | Lag | λ across seeds | Neighbour partial R² across seeds | Largest abs(residual ρ) at lag ≥2 in any seed | Aligned λ | Aligned neighbour partial R² | Aligned space ρ₁ / ρ₂ / ρ₄ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1/128 | P/4 | 0.75199 to 0.75559 | 0.044585 to 0.046531 | 0.19182 | 0.75267 | 0.04522 | -0.15609 / -0.18996 / -0.022783 |
| 1/128 | P | 1.0008 to 1.005 | 1.069e-05 to 8.2837e-05 | 0.13562 | 1.0003 | 3.7178e-05 | -0.2215 / -0.13181 / -0.024164 |
| 1/128 | 2P | 0.99454 to 1.0039 | 6.1201e-06 to 2.8837e-05 | 0.13564 | 0.99941 | 1.6754e-06 | -0.22155 / -0.13181 / -0.02415 |
| 1/256 | P/4 | 0.74932 to 0.75296 | 0.043689 to 0.045505 | 0.19239 | 0.75285 | 0.044743 | -0.15251 / -0.19008 / -0.022792 |
| 1/256 | P | 0.99979 to 1.0025 | 4.0653e-06 to 6.7279e-05 | 0.13667 | 1.0042 | 3.0535e-05 | -0.21799 / -0.13273 / -0.023694 |
| 1/256 | 2P | 0.99554 to 1.0021 | 3.0309e-06 to 3.0298e-05 | 0.13686 | 0.99875 | 7.4673e-06 | -0.21809 / -0.13268 / -0.023597 |

| s | Lag | Pooled abs(ρ) < 0.05 at all lags ≥2 | Histories breaching 0.05 |
| --- | --- | --- | --- |
| 1/128 | P/4 | no | 7 |
| 1/128 | P | no | 7 |
| 1/128 | 2P | no | 7 |
| 1/256 | P/4 | no | 7 |
| 1/256 | P | no | 7 |
| 1/256 | 2P | no | 7 |

A coefficient λ near one for Δc is equivalent to a coefficient near zero for the future state given its current own state. Residual correlations characterize linear dependence. The same residual covariance is compatible with different joint distributions.

The canonical orbit repeats the scalar V_s after P. At multiples of P both cell deviations vanish. At the staggered times the cell patterns can move between labeled cells, so the P and 2P targets vary. The binary and near-binary residuals show strong spatial recurrence at lag four, even after the neighbour fit.

## Reproduction and validation

| History | Seed | Wall (s) |
| --- | --- | --- |
| rnd01 | [0.5840611306312012, 0.057045812400388196, 0.8780283506902059] | 10.50 |
| rnd02 | [0.0903396660510849, 0.6638416188881417, 0.735551108845849, 0.8717858838961519] | 10.54 |
| rnd03 | [0.3120539775809337, 0.0015136201865861842, 0.20614650919043886] | 10.70 |
| rnd04 | [0.34239558845441753, 0.6293237500341567, 0.9911544276593113] | 10.75 |
| rnd05 | [0.07397775956572372, 0.8372569946925565, 0.5151068908817132, 0.622916415053258] | 10.42 |
| rnd06 | [0.07227216810786885, 0.39561299817738005] | 10.48 |
| golden | [0.0, 0.2718281828, 0.6180339887] | 10.56 |
| binary | [0.0] | 6.18 |
| near2_e6 | [0, 0.500001] | 10.70 |

The independent centre-field checks agreed to 8.42e-13, count checks to 0, and scales.V checks to 8.34e-15. The reruns reproduced 458,752 saved LYA3 coordinates exactly.

Build lya6_cells.cpp with C++17 -O3 as lya6_cells_wrapped, then run lya6_run.py with the wrapped_ tag. The raw binary layout is one V value followed by four pairs of c and d arrays, each of length M. The pooled, aligned and per-seed regressions are in lya6_models.csv, lya6_aligned.csv and lya6_by_seed.csv. Measurements used nice -n 19, with no more than two concurrent single-threaded jobs.

The initial pilot had an unwrapped last centre at shift 3s/4. The reported measurements use the fresh wrapped runs, which passed the direct modulo-circle checks.

Analysis and validation wall time was 10.34 s.
