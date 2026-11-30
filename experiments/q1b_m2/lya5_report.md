# Empirical matched lengths and uncovered peaks

The 11 requested seeds were rerun to total length 131,072 with the validated C++17 greedy solver and its absolute potential tie tolerance of 1e-9. Every insertion matched the corresponding saved LYA3 coordinate. The time grid has 128 samples per octave, rounded to n, plus seed starts, powers of two and their neighbours, and six previously identified peak times. Maxima and cases refer to this sampled grid.

### Matching and index conventions

The chronological order tested reverses Lean’s newest-first lists. At each power H allowed by m+H+n%H ≤ n, the completed block and final fragment have independent rotations and share the strict δ < 1/4 cap. For a block of length k, use a translated dyadic grid with denominator Q equal to the next power of two ≥ k. Relative to its oldest point, a feasible match uniquely rounds each difference to the Q-grid because the difference of its two fitting errors is strictly less than 1/(2H). Half the span of the rounded residuals, in H units, is the smallest possible scaled maximum error. The recursion tests chronological antipodal pairs and then their doubled first coordinates, retaining an unpaired last point. An even antipodal history projects to its doubled greedy history. A minimizer’s antipode is the unique next minimum. This checks every possible tie order. The numerical guard conservatively withholds borderline matches.

Write J=⌊log₂ n⌋, L=⌊√J⌋, a=⌊(J−2L)₊/2⌋, and u=min(a,⌊(log₂H−L)₊/2⌋). The detail strip uses L+2u+R ≤ j ≤ J−L. Here V_j uses width 2^−(j+1). Lean's detail at index j is V_{j+1}−V_j/4, with width 2^−(j+2). Lean pair starts additionally satisfy j=L+2i and i<a. Sliding pairs use every detail index and give a broader comparison. Pair and detail are measured separately.

## Matched lengths

| Seed | Times | Median H | Max H | n at max H (first) | Final H | Times with u>0 | Max u | Largest accepted δ fit | Guarded higher candidates |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| near2_e3 | 1418 | 2 | 64 | 128 | 2 | 183 | 1 | 0.2497770 | 0 |
| near3_e3 | 1417 | 2 | 64 | 192 | 2 | 270 | 2 | 0.2497502 | 0 |
| near2_e4 | 1418 | 4 | 512 | 1024 | 2 | 555 | 2 | 0.2498761 | 0 |
| near3_e4 | 1417 | 4 | 512 | 2048 | 4 | 618 | 2 | 0.2499889 | 0 |
| near2_e5 | 1418 | 32 | 1024 | 4096 | 2 | 744 | 3 | 0.2499458 | 0 |
| near3_e5 | 1417 | 128 | 4096 | 8192 | 4 | 916 | 3 | 0.2499844 | 0 |
| near2_e6 | 1418 | 256 | 16384 | 32768 | 4 | 1171 | 4 | 0.2499950 | 0 |
| near3_e6 | 1417 | 64 | 1024 | 2048 | 2 | 839 | 3 | 0.2499702 | 0 |
| lattice12 | 1408 | 8 | 32 | 128 | 8 | 110 | 1 | 0.2493811 | 0 |
| lattice24 | 1396 | 16 | 64 | 256 | 16 | 471 | 2 | 0.2493811 | 0 |
| lattice48 | 1372 | 32 | 128 | 512 | 32 | 1130 | 2 | 0.2493811 | 0 |

The floating-point guard left different lower and upper lengths at 0 sampled states. At H=0, the index offset uses Lean’s Nat.log 2 0 = 0.

## Maximum excess by seed and transition band

Cells list **excess · n · j · H · log₂H−j · ns**. Pair maxima use Lean's disjoint starts in the full-strip column and sliding starts in the depth column. Detail maxima use every allowed detail index. The depth is calculated at each quantity's own width.

| Seed | R | Pair, full strip | Detail, full strip | Pair, ns≥64 | Detail, ns≥64 |
| --- | --- | --- | --- | --- | --- |
| near2_e3 | 0 | +0.00068134 · 596 · 3 · 4 · -1 · 37.25 | +0.00658992 · 14,155 · 3 · 2 · -2 · 442.3 | -0.00542211 · 34,034 · 3 · 4 · -1 · 2127 | +0.00658992 · 14,155 · 3 · 2 · -2 · 442.3 |
| near2_e3 | 2 | -0.00259574 · 401 · 4 · 4 · -2 · 12.53 | +0.00633772 · 334 · 5 · 8 · -2 · 2.609 | -0.01805101 · 29,886 · 5 · 2 · -4 · 467 | -0.00719186 · 50,262 · 5 · 4 · -3 · 392.7 |
| near2_e3 | 4 | -0.02752361 · 19,911 · 7 · 2 · -6 · 77.78 | -0.00283855 · 320 · 6 · 8 · -3 · 1.25 | -0.02752361 · 19,911 · 7 · 2 · -6 · 77.78 | -0.01098321 · 37,316 · 7 · 2 · -6 · 72.88 |
| near3_e3 | 0 | +0.00593778 · 496 · 4 · 4 · -2 · 15.5 | +0.01131439 · 496 · 3 · 4 · -1 · 15.5 | +0.00307595 · 55,709 · 3 · 2 · -2 · 3482 | +0.00207598 · 4,792 · 3 · 2 · -2 · 149.8 |
| near3_e3 | 2 | +0.00593778 · 496 · 4 · 4 · -2 · 15.5 | +0.00436242 · 384 · 6 · 16 · -2 · 1.5 | -0.01225974 · 9,179 · 5 · 2 · -4 · 143.4 | -0.00540003 · 11,094 · 5 · 2 · -4 · 86.67 |
| near3_e3 | 4 | -0.02777863 · 29,088 · 7 · 1 · -7 · 113.6 | +0.00346479 · 403 · 6 · 8 · -3 · 1.574 | -0.02777863 · 29,088 · 7 · 1 · -7 · 113.6 | -0.01142604 · 35,349 · 7 · 2 · -6 · 69.04 |
| near2_e4 | 0 | -0.00039866 · 278 · 4 · 32 · +1 · 8.688 | +0.00670962 · 1,972 · 5 · 4 · -3 · 15.41 | -0.00080738 · 3,041 · 4 · 2 · -3 · 95.03 | +0.00616799 · 7,155 · 3 · 4 · -1 · 223.6 |
| near2_e4 | 2 | -0.00141989 · 3,041 · 5 · 2 · -4 · 47.52 | +0.00670962 · 1,972 · 5 · 4 · -3 · 15.41 | -0.01323865 · 62,757 · 5 · 2 · -4 · 980.6 | -0.00507598 · 12,230 · 5 · 1 · -5 · 95.55 |
| near2_e4 | 4 | -0.01885160 · 4,208 · 7 · 2 · -6 · 16.44 | +0.00103465 · 2,449 · 8 · 2 · -7 · 2.392 | -0.02968987 · 18,861 · 7 · 4 · -5 · 73.68 | -0.01118017 · 32,946 · 7 · 2 · -6 · 64.35 |
| near3_e4 | 0 | +0.00341567 · 3,696 · 3 · 2 · -2 · 231 | +0.00424960 · 3,025 · 5 · 2 · -4 · 23.63 | +0.00341567 · 3,696 · 3 · 2 · -2 · 231 | +0.00382711 · 21,133 · 3 · 2 · -2 · 660.4 |
| near3_e4 | 2 | -0.00634187 · 2,599 · 5 · 16 · -1 · 40.61 | +0.00424960 · 3,025 · 5 · 2 · -4 · 23.63 | -0.01047069 · 4,141 · 5 · 4 · -3 · 64.7 | +0.00061119 · 8,236 · 5 · 4 · -3 · 64.34 |
| near3_e4 | 4 | -0.01157202 · 4,208 · 7 · 4 · -5 · 16.44 | +0.00317250 · 3,539 · 8 · 2 · -7 · 3.456 | -0.02778818 · 23,170 · 7 · 2 · -6 · 90.51 | -0.01045615 · 40,473 · 7 · 2 · -6 · 79.05 |
| near2_e5 | 0 | +0.00309966 · 12,634 · 3 · 2 · -2 · 789.6 | +0.00456975 · 8,148 · 5 · 2 · -4 · 63.66 | +0.00309966 · 12,634 · 3 · 2 · -2 · 789.6 | +0.00181876 · 8,236 · 5 · 8 · -2 · 64.34 |
| near2_e5 | 2 | -0.00666522 · 8,236 · 5 · 8 · -2 · 128.7 | +0.00456975 · 8,148 · 5 · 2 · -4 · 63.66 | -0.00666522 · 8,236 · 5 · 8 · -2 · 128.7 | +0.00181876 · 8,236 · 5 · 8 · -2 · 64.34 |
| near2_e5 | 4 | -0.00713458 · 8,060 · 7 · 2 · -6 · 31.48 | +0.00433971 · 5,547 · 8 · 2 · -7 · 5.417 | -0.01788437 · 32,591 · 7 · 2 · -6 · 127.3 | -0.00760725 · 32,946 · 7 · 2 · -6 · 64.35 |
| near3_e5 | 0 | +0.00037423 · 16,473 · 5 · 4 · -3 · 257.4 | +0.00390461 · 16,473 · 4 · 4 · -2 · 257.4 | +0.00057519 · 16,473 · 6 · 4 · -4 · 128.7 | +0.00390461 · 16,473 · 4 · 4 · -2 · 257.4 |
| near3_e5 | 2 | +0.00037423 · 16,473 · 5 · 4 · -3 · 257.4 | +0.00352392 · 16,208 · 7 · 2 · -6 · 31.66 | +0.00057519 · 16,473 · 6 · 4 · -4 · 128.7 | +0.00274856 · 32,946 · 7 · 2 · -6 · 64.35 |
| near3_e5 | 4 | -0.00974623 · 32,591 · 7 · 2 · -6 · 127.3 | +0.00352392 · 16,208 · 7 · 2 · -6 · 31.66 | -0.00974623 · 32,591 · 7 · 2 · -6 · 127.3 | +0.00274856 · 32,946 · 7 · 2 · -6 · 64.35 |
| near2_e6 | 0 | -0.00245143 · 49,991 · 7 · 256 · +1 · 195.3 | +0.00398543 · 66,971 · 10 · 2 · -9 · 16.35 | -0.00245143 · 49,991 · 7 · 256 · +1 · 195.3 | +0.00362543 · 50,262 · 6 · 16 · -2 · 196.3 |
| near2_e6 | 2 | -0.00319900 · 50,535 · 9 · 4 · -7 · 49.35 | +0.00398543 · 66,971 · 10 · 2 · -9 · 16.35 | -0.01198012 · 65,182 · 8 · 2 · -7 · 127.3 | +0.00362543 · 50,262 · 6 · 16 · -2 · 196.3 |
| near2_e6 | 4 | -0.00319900 · 50,535 · 9 · 4 · -7 · 49.35 | +0.00398543 · 66,971 · 10 · 2 · -9 · 16.35 | -0.01198012 · 65,182 · 8 · 2 · -7 · 127.3 | +0.00362104 · 65,892 · 8 · 4 · -6 · 64.35 |
| near3_e6 | 0 | +0.00998222 · 35,928 · 3 · 4 · -1 · 2246 | +0.00369852 · 16,296 · 6 · 4 · -4 · 63.66 | +0.00998222 · 35,928 · 3 · 4 · -1 · 2246 | +0.00328802 · 16,473 · 6 · 4 · -4 · 64.35 |
| near3_e6 | 2 | -0.00100876 · 8,371 · 7 · 64 · -1 · 32.7 | +0.00369852 · 16,296 · 6 · 4 · -4 · 63.66 | -0.00823715 · 8,648 · 6 · 8 · -3 · 67.56 | +0.00328802 · 16,473 · 6 · 4 · -4 · 64.35 |
| near3_e6 | 4 | -0.01337980 · 16,296 · 7 · 4 · -5 · 63.66 | +0.00341727 · 16,208 · 7 · 2 · -6 · 31.66 | -0.01431047 · 32,591 · 7 · 2 · -6 · 127.3 | +0.00041109 · 32,946 · 7 · 2 · -6 · 64.35 |
| lattice12 | 0 | +0.01997528 · 19,803 · 3 · 8 · +0 · 1238 | +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | +0.01997528 · 19,803 · 3 · 8 · +0 · 1238 | +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 |
| lattice12 | 2 | +0.00510304 · 511 · 4 · 8 · -1 · 15.97 | +0.00731357 · 440 · 4 · 8 · -1 · 6.875 | +0.00482655 · 8,742 · 5 · 8 · -2 · 136.6 | +0.00258771 · 13,703 · 5 · 4 · -3 · 107.1 |
| lattice12 | 4 | -0.01938457 · 5,952 · 7 · 8 · -4 · 23.25 | -0.00305722 · 41,360 · 7 · 16 · -3 · 80.78 | -0.02005595 · 61,746 · 7 · 8 · -4 · 241.2 | -0.00305722 · 41,360 · 7 · 16 · -3 · 80.78 |
| lattice24 | 0 | +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | +0.01873845 · 4,639 · 4 · 16 · +0 · 72.48 | +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | +0.01873845 · 4,639 · 4 · 16 · +0 · 72.48 |
| lattice24 | 2 | +0.00718048 · 1,024 · 5 · 16 · -1 · 16 | +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | +0.00482655 · 17,484 · 6 · 16 · -2 · 136.6 | +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 |
| lattice24 | 4 | -0.01253868 · 19,696 · 7 · 16 · -3 · 76.94 | -0.00286688 · 11,839 · 7 · 16 · -3 · 23.12 | -0.01253868 · 19,696 · 7 · 16 · -3 · 76.94 | -0.00312252 · 82,719 · 8 · 32 · -3 · 80.78 |
| lattice48 | 0 | +0.01540455 · 67,335 · 4 · 16 · +0 · 2104 | +0.02222069 · 9,280 · 5 · 32 · +0 · 72.5 | +0.01997528 · 79,212 · 5 · 32 · +0 · 1238 | +0.02222069 · 9,280 · 5 · 32 · +0 · 72.5 |
| lattice48 | 2 | +0.00482655 · 34,968 · 7 · 32 · -2 · 136.6 | +0.00655747 · 1,750 · 6 · 16 · -2 · 6.836 | +0.00482655 · 34,968 · 7 · 32 · -2 · 136.6 | +0.00405966 · 89,872 · 7 · 32 · -2 · 175.5 |
| lattice48 | 4 | -0.00455336 · 54,811 · 7 · 16 · -3 · 214.1 | +0.00237552 · 27,406 · 7 · 16 · -3 · 53.53 | -0.00455336 · 54,811 · 7 · 16 · -3 · 214.1 | +0.00228332 · 54,811 · 7 · 16 · -3 · 107.1 |

## Pooled maxima and threshold exceedances

| Scope | R | Pair rows | Detail rows | Largest pair excess | Largest detail excess | Pair cases >0.002 | Detail cases >0.002 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Full strip, disjoint | 0 | 27062 | 77061 | lattice24 · +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | lattice12 · +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | 48 | 480 |
| Full strip, disjoint | 2 | 17808 | 48912 | lattice24 · +0.00718048 · 1,024 · 5 · 16 · -1 · 16 | lattice24 · +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | 8 | 214 |
| Full strip, disjoint | 4 | 9910 | 31058 | near2_e6 · -0.00319900 · 50,535 · 9 · 4 · -7 · 49.35 | near2_e5 · +0.00433971 · 5,547 · 8 · 2 · -7 · 5.417 | 0 | 105 |
| Full strip, sliding | 0 | 77061 | 77061 | lattice24 · +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | lattice12 · +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | 104 | 480 |
| Full strip, sliding | 2 | 48912 | 48912 | lattice24 · +0.00718048 · 1,024 · 5 · 16 · -1 · 16 | lattice24 · +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | 13 | 214 |
| Full strip, sliding | 4 | 31058 | 31058 | near3_e3 · +0.00231680 · 426 · 6 · 8 · -3 · 3.328 | near2_e5 · +0.00433971 · 5,547 · 8 · 2 · -7 · 5.417 | 3 | 105 |
| Depth ≥64, disjoint | 0 | 17567 | 24645 | lattice24 · +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | lattice12 · +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | 35 | 126 |
| Depth ≥64, disjoint | 2 | 9921 | 11611 | lattice12 · +0.00482655 · 8,742 · 5 · 8 · -2 · 136.6 | lattice24 · +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | 3 | 16 |
| Depth ≥64, disjoint | 4 | 3853 | 2687 | lattice48 · -0.00455336 · 54,811 · 7 · 16 · -3 · 214.1 | near2_e6 · +0.00362104 · 65,892 · 8 · 4 · -6 · 64.35 | 0 | 3 |
| Depth ≥64, sliding | 0 | 32291 | 24645 | lattice24 · +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | lattice12 · +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | 51 | 126 |
| Depth ≥64, sliding | 2 | 17679 | 11611 | lattice24 · +0.00482655 · 17,484 · 6 · 16 · -2 · 136.6 | lattice24 · +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | 4 | 16 |
| Depth ≥64, sliding | 4 | 6529 | 2687 | lattice48 · -0.00455336 · 54,811 · 7 · 16 · -3 · 214.1 | near2_e6 · +0.00362104 · 65,892 · 8 · 4 · -6 · 64.35 | 0 | 3 |
| Depth ≥64, coarser for both | 0 | 32291 | 32291 | lattice24 · +0.03338662 · 4,301 · 3 · 16 · +1 · 268.8 | lattice12 · +0.02222069 · 2,320 · 3 · 8 · +0 · 72.5 | 51 | 160 |
| Depth ≥64, coarser for both | 2 | 17679 | 17679 | lattice24 · +0.00482655 · 17,484 · 6 · 16 · -2 · 136.6 | lattice24 · +0.01267124 · 17,484 · 5 · 16 · -1 · 136.6 | 4 | 30 |
| Depth ≥64, coarser for both | 4 | 6529 | 6529 | lattice48 · -0.00455336 · 54,811 · 7 · 16 · -3 · 214.1 | near2_e6 · +0.00371173 · 66,250 · 9 · 2 · -8 · 32.35 | 0 | 10 |

Each case in the next table is a single seed/time/index. The list uses sliding pairs and the coarser depth cut for both energies, so it also contains every stricter-depth detail case. Rmax is the largest transition offset retaining the row. The column Lean pair identifies disjoint pair starts.

| Seed | Kind | Cases | n range | Lean j values | H values | Top excess |
| --- | --- | --- | --- | --- | --- | --- |
| near2_e3 | detail | 2 | 14155–16384 | 3 | 2 | +0.00658992 |
| near3_e3 | pair | 1 | 55709–55709 | 3 | 2 | +0.00307595 |
| near3_e3 | detail | 1 | 4792–4792 | 3 | 2 | +0.00207598 |
| near2_e4 | detail | 5 | 2037–7155 | 3, 4 | 2, 4 | +0.00616799 |
| near3_e4 | pair | 2 | 3371–3696 | 3 | 2 | +0.00341567 |
| near3_e4 | detail | 6 | 3041–21595 | 3, 4, 5 | 1, 2 | +0.00382711 |
| near2_e5 | pair | 1 | 12634–12634 | 3 | 2 | +0.00309966 |
| near2_e5 | detail | 1 | 8148–8148 | 5 | 2 | +0.00456975 |
| near3_e5 | detail | 10 | 12910–32946 | 3, 4, 5, 6, 7 | 2, 4, 8, 32 | +0.00390461 |
| near2_e6 | detail | 7 | 50262–131032 | 5, 6, 8, 9 | 2, 4, 16 | +0.00371173 |
| near3_e6 | pair | 1 | 35928–35928 | 3 | 4 | +0.00998222 |
| near3_e6 | detail | 5 | 8601–16562 | 4, 5, 6, 7 | 2, 4, 8 | +0.00369852 |
| lattice12 | pair | 9 | 2150–21019 | 3, 4, 5 | 8, 16 | +0.01997528 |
| lattice12 | detail | 35 | 1041–124837 | 3, 4, 5 | 4, 8, 16 | +0.02222069 |
| lattice24 | pair | 18 | 1058–42037 | 3, 4, 5, 6 | 8, 16, 32 | +0.03338662 |
| lattice24 | detail | 43 | 1488–107856 | 3, 4, 5, 6 | 8, 16, 32 | +0.01873845 |
| lattice48 | pair | 19 | 2819–96075 | 3, 4, 5, 6, 7 | 16, 32, 64 | +0.01997528 |
| lattice48 | detail | 45 | 2685–129660 | 3, 4, 5, 6, 7 | 16, 32, 64 | +0.02222069 |

The [complete case list](lya5_exceedances.csv) contains 211 rows, with their energies and retained R values.

## Numerical checks and timings

40998 ordered tests, including 40346 complete grid permutations, 5 guarded, zero decided mismatches.
Independent scales.V checks at 9 maxima agreed to 5.17e-15; exact integer-potential checks accepted 3588 complete measured small matches.

| Seed | Wall (s) | Geometric and anchor times |
| --- | --- | --- |
| near2_e3 | 29.71 | 1418 |
| near3_e3 | 29.74 | 1417 |
| near2_e4 | 29.72 | 1418 |
| near3_e4 | 29.63 | 1417 |
| near2_e5 | 29.47 | 1418 |
| near3_e5 | 28.79 | 1417 |
| near2_e6 | 26.80 | 1418 |
| near3_e6 | 29.43 | 1417 |
| lattice12 | 29.73 | 1408 |
| lattice24 | 29.48 | 1396 |
| lattice48 | 28.48 | 1372 |

Reproduce with C++17 -O3 using lya5_scan.cpp, lya5_run.py, lya5_verify.py, lya5_band_verify.py, and lya5_report.py. The measured bands and matching records are in lya5_*_bands.csv and lya5_*_states.csv. Numerical runs used nice -n 19 with one compute thread per job and at most two concurrent jobs.

Report generation took 1.00 s.
