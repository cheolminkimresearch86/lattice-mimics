# Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process

Cheolmin Kim · [Paper v1.0.1](https://doi.org/10.5281/zenodo.25509355) · [Original code and verification records](https://github.com/cheolminkimresearch86/lattice-mimics/tree/6a7ebe0209b42f1e9be2874377bc9f373b0b8653)

## Reading the comparison

The single entry Mimics.lattice_classification compares the following conjunction. See Challenge.lean for all definitions and Solution.lean for the proof through Mimics.classification_101. The two modules are compiled separately. The sole statement placeholder in Challenge is never imported by Solution.

A configuration assigns nonnegative integer multiplicities to real locations and is locally finite. A mimic matches every positive factorial moment of the sine process against Schwartz tests with compact Fourier support in the open box of radius B. Distinct labels may have the same position. Almost sure summability and integrability are required. The Fourier convention uses exp(−2πi x·ξ). Sites have position a(j+θ), with integer j and 0 ≤ θ < 1. A joint law need not be a product.

* **Reference.** For 0 < a < 1 the simple count law with finite inclusion probabilities given by determinants of the sampled sine kernel exists uniquely. Write ρ for the probability that site zero is occupied and the next occupied site is an odd number of steps away. This is a rate per site, without conditioning on occupancy. Set h = (1−ρ)/2.
* **A.** For B > 0 any fixed open interval empty almost surely has length at most 1/(1+B), even without lattice support. Equality is attainable. For a > 0 a common-grid mimic exists exactly when a(1+B) ≤ 1. Every deterministic offset is possible there. This resolves the remaining existence region in the Lagarias–Rodgers diagram.
* **B.** If 0 < a < 1, B > 0 and aB < h, the existence inequality is strict. Both the reference and a shift-ergodic law with counts at most two and positive mean ordered contact c match on every specified grid. For the latter law every independent offset works. Uniform phase gives physical ergodicity, unit intensity and ordered coincidence rate c/a.
* **C.** Assume a,B > 0, a(1+B) ≤ 1 and aB ≥ h, including equality. On each specified grid the only possible count law is the reference, without stationarity or a count cap. Physical stationarity forces the uniform independent phase and the reference. Under independence the reference is forced and every phase distribution works, with unit intensity exactly for uniform phase.

General nonstationary dependent phases are outside C. Count uniqueness can fail even for simple processes. Multiplicity for h ≤ aB < 1/2 in this class remains open. No zeta hypothesis enters. Appendix B describes differences of proof route, including integer observation points and relaxed uniform bounds in the potential argument. The sharper intermediate constants and every real-point asymptotic are not claimed here. Neither the auxiliary results nor the illustrative numerical code are separate comparison targets.

## Reproduction

Use Lean 4.36.0 and the pinned Lake manifest. Run these commands from this directory.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Mimics.lattice_classification
LEAN
```

Only propext, Classical.choice and Quot.sound are permitted. The frozen checker reports concern the original proof development. A new Comparator run must check this submission. Use comparator.json at the repository root.

The author developed this work with AI assistance for proof search, formalization, computational checks, review and English writing. No external human review is asserted. See formalization.yaml and NOTICE.md for provenance and Work2 reuse. This code edition is distributed under Apache-2.0. The separately published paper retains its CC BY 4.0 terms.
