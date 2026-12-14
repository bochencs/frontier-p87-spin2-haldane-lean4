# Verification record

## Result

`P87.frontier_projector` gives $t=0$, gap $3/16$, cutoff $9$. The ground energy is zero. `P87.projector_gap` includes odd lengths as well. The weighted four-site certificate replaces the unproved seven-site positivity premise of the earlier argument.

## Exact checks

The Casimir identity covers all $25^2$ entries. The four-site calculation partitions $5^4=625$ basis states by total down index. These are the dimensions and positive pivot counts from independent integer elimination:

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

The default build completes with two module-system advisories. The transcript records the declarations `casimir_projector`, `ground_exists`, `spectral_gap`, `all_blocks`, `four_site`, `projector_gap` and `frontier_projector`. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`. The verbose replay covers the root and its 25 supporting modules.
