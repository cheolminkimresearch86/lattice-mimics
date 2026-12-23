# Attribution and provenance

Cheolmin Kim, *Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process*, v1.2.0 (2026).

The Work2 directory contains 46 modules from the author's earlier project [Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function](https://github.com/cheolminkimresearch86/half-lattice-rigidity/tree/c0d12a27d91376a8c1851b61a2c43a5083df6793), distributed under Apache-2.0 for the author's code. Its [attribution notice](https://github.com/cheolminkimresearch86/half-lattice-rigidity/blob/c0d12a27d91376a8c1851b61a2c43a5083df6793/NOTICE.md) describes the broader project.

The [file ledger](Work2.tsv) records both hashes for each reused module. Of the 46 files, 38 retain the original bytes. Seven narrow tactic imports. W8CellTensor expresses the same recursion through Nat.rec. This selection supplies point-process and analytic tools. It introduces no Riemann hypothesis assumption and includes no external zeta source tree.

The pinned Lean distribution provides Lean, Lake and proof checking tools. Mathlib and its upstream packages are identified in [lake-manifest.json](lake-manifest.json). They are obtained separately under their own terms. The recorded verification used leanchecker, Nanoda and Con-Ron.

This revision retains the 685 mathematical source files from the earlier
[Palomar comparison](https://github.com/cheolminkimresearch86/lattice-mimics/tree/747c1138c1d88e6a34b5361ed322283e18a5dd88).
It adds 48 Mimics modules from v1.1.0 and 48 Revision modules from v1.2.0,
an aggregate import and a revised Solution.lean. The Lake targets, documentation
and comparison metadata have been updated on 23 December 2026.
The stand-alone Challenge and its target configuration remain unchanged.

Cheolmin Kim, 2026. The author's code is available under the Apache License 2.0.
The separate [v1.0.1 paper](https://doi.org/10.5281/zenodo.25509355)
retains its original terms. AI tools assisted with proof development, formalization,
review, computation and writing. No endorsement by tool developers or cited
researchers is implied.
