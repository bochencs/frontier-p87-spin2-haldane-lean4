# Frontier 87 · Spin-2 periodic chains

`P87.frontier_projector` proves a uniform gap of at least $3/16$ at $t=0$ for every even ring of length $L\ge 9$. `P87.projector_gap` drops the parity restriction. Both use complex states on all $5^L$ configurations.

`P87.GapAt` requires nonzero eigenvectors at both the ground energy $e_0$ and the least energy $e_1>e_0$. All eigenvalues are real and either equal $e_0$ or are at least $e_1$. At the projector endpoint, $e_0=0$ and $3/16\le e_1\le L$. The constant state has energy $L$, so the finite set of positive eigenvalues is nonempty. Its minimum, not necessarily $L$, gives the first excitation.

The interpolation is

$$
H_t=(1-t)\sum_i P^{(4)}_{i,i+1}+t\sum_i \mathbf S_i\cdot\mathbf S_{i+1}.
$$

The proved endpoint is the spin-4 bond projector. The gap for $0<t\le 1$, including the Heisenberg endpoint, remains open here. The parameter score is $100t=0$.

## Proof map

- `lean/P87.lean` defines the path and the uniform gap, collects the sector results and states the unconditional theorems.
- `lean/P87/Model.lean` identifies the projector by its Casimir polynomial, proves the projection identities and constructs a nonzero periodic ground state.
- `lean/P87/Checker.lean`, `Sound.lean`, `Natural.lean` and `Decode.lean` implement and justify exact elimination. `Block0.lean` through `Block16.lean` check all sectors.
- `lean/P87/Local.lean` and `Energy.lean` identify the integer matrices with the four-site quadratic form. `Transfer.lean` sums that form on the ring and proves `P87.chain_gap` from four-site positivity.
- `Proof.md` gives the argument and `log.md` records the checks.

## Reproduction

Run `lake build && lake env leanchecker --verbose` in `lean/` with the pinned Lean 4.35.0 toolchain and manifest. Compare the replayed modules and axiom lists with `proof_verification_output.txt`. From the repository root, run `python3 -B verify.py` for the independent integer checks and transcript checks, then `shasum -a 256 -c SHA256SUMS` for file integrity.

## References

- S. Knabe, *Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets*, Journal of Statistical Physics **52** (1988), 627–638. DOI: `10.1007/BF01019721`.
- S. Todo and K. Kato, *Cluster algorithms for general-S quantum spin systems*, arXiv:`cond-mat/9911047`. The spin-2 numerical estimate concerns $t=1$.
