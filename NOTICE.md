# Attribution and provenance

Cheolmin Kim, *Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process*, v1.0.1 (2026).

The Work2 directory contains 46 modules from the author's earlier project [Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function](https://github.com/cheolminkimresearch86/half-lattice-rigidity/tree/c0d12a27d91376a8c1851b61a2c43a5083df6793), distributed under Apache-2.0 for the author's code. Its [attribution notice](https://github.com/cheolminkimresearch86/half-lattice-rigidity/blob/c0d12a27d91376a8c1851b61a2c43a5083df6793/NOTICE.md) describes the broader project.

The [file ledger](Work2.tsv) records both hashes for each reused module. Of the 46 files, 38 retain the original bytes. Seven narrow tactic imports. W8CellTensor expresses the same recursion through Nat.rec. This selection supplies point-process and analytic tools. It introduces no Riemann hypothesis assumption and includes no external zeta source tree.

The pinned Lean distribution provides Lean, Lake and proof checking tools. Mathlib and its upstream packages are identified in [lake-manifest.json](lake-manifest.json). They are obtained separately under their own terms. The recorded verification used leanchecker, Nanoda and Con-Ron.

AI tools assisted with the development and review of proofs, formalization, computational checks and preparation of the English manuscript. See the author's declaration on page 51. No endorsement by tool developers or cited researchers is implied.

This Lean edition adds a stand-alone statement extracted from Work2 and Mimics, a proof entry point, Lake targets and registration metadata. The manuscript and the original distribution documentation are available separately at https://doi.org/10.5281/zenodo.25509355. This edition does not relicense those works.
