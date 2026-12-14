# Verification record

## Result

`P87.frontier_projector` gives $t=0$, gap at least $3/16$, cutoff $9$. `P87.projector_gap` includes odd lengths as well. Both require attained energies $e_0=0$ and $e_1>0$. The constant state witnesses energy $L$; minimization over the nonempty finite positive spectrum gives $e_1$. A zero operator cannot satisfy these conclusions.

## Exact checks

The Casimir identity covers all $25^2$ entries. The independent check also sums each row of the Casimir numerator and obtains $40320$, confirming that the normalized projector fixes the constant vector. The four-site calculation partitions $5^4=625$ basis states by total down index. These are the dimensions and positive pivot counts from independent integer elimination:

| Index | Dimension | Positive pivots |
|---|---:|---:|
| 0, 16 | 1 | 1 |
| 1, 15 | 4 | 4 |
| 2, 14 | 10 | 10 |
| 3, 13 | 20 | 19 |
| 4, 12 | 35 | 31 |
| 5, 11 | 52 | 42 |
| 6, 10 | 68 | 50 |
| 7, 9 | 80 | 55 |
| 8 | 85 | 57 |

Each paired row gives counts per sector. The total positive rank is $481$. All 17 sectors are checked separately in the formal proof.

## Formal dependencies

The Lake package and library are both named `P87` so that `lake env leanchecker --verbose` finds the library without an explicit module argument.

The Lean 4.35.0 build and verbose replay are recorded in `proof_verification_output.txt`. The axiom checks cover `casimir_projector`, `ground_exists`, `spectral_gap`, `H_squared`, `constant_excitation`, `chain_gap`, `endpoint_of_four`, `all_blocks`, `four_site`, `projector_gap` and `frontier_projector`. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`. The verbose replay covers the root and its 25 supporting modules.
