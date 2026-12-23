# Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process

Cheolmin Kim · Paper I v1.2.0 · Lean 4.36.0

The single comparison target is `Mimics.lattice_classification`, of type
`Mimics.ClassificationGoal`. Its proof now calls
`Mimics.Paper.classification_main` in [Revision/Route.lean](Revision/Route.lean).
The stand-alone [Challenge](Challenge.lean) is identical to the one used for
[Palomar 000082 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000082&version=1).
That record certifies the earlier proof through `Mimics.classification_101`.
The DOI in Challenge and formalization.yaml identifies [the earlier manuscript](https://doi.org/10.5281/zenodo.25509355).

## Statements

A configuration assigns nonnegative integer multiplicities to real locations and is locally finite. A mimic matches every positive factorial moment of the sine process against Schwartz tests with compact Fourier support in the open box of radius B. Distinct labels may have the same position. Almost sure summability and integrability are required. The Fourier convention uses exp(−2πi x·ξ). Sites have position a(j+θ), with integer j and 0 ≤ θ < 1. A joint law need not be a product.

* **Reference.** For 0 < a < 1 the simple count law with finite inclusion probabilities given by determinants of the sampled sine kernel exists uniquely. Write ρ for the probability that site zero is occupied and the next occupied site is an odd number of steps away. This is a rate per site, without conditioning on occupancy. Set h = (1−ρ)/2.
* **A.** For B > 0 any fixed open interval empty almost surely has length at most 1/(1+B), even without lattice support. Equality is attainable. For a > 0 a common-grid mimic exists exactly when a(1+B) ≤ 1. Every deterministic offset is possible there. This resolves the remaining existence region in the Lagarias–Rodgers diagram.
* **B.** If 0 < a < 1, B > 0 and aB < h, the existence inequality is strict. Both the reference and a shift-ergodic law with counts at most two and positive mean ordered contact c match on every specified grid. For the latter law every independent offset works. Uniform phase gives physical ergodicity, unit intensity and ordered coincidence rate c/a.
* **C.** Assume a,B > 0, a(1+B) ≤ 1 and aB ≥ h, including equality. On each specified grid the only possible count law is the reference, without stationarity or a count cap. Physical stationarity forces the uniform independent phase and the reference. Under independence the reference is forced and every phase distribution works, with unit intensity exactly for uniform phase.

For a dependent nonstationary offset, uniqueness of the count law can fail even when all sites are simple.
The possibility of multiple occupancy for h ≤ aB < 1/2 within the existence range is open in this class.

## Reading the proof

- [Targets](Mimics/Targets.lean) specifies the hypotheses and conclusions. Only
  the question file contains a statement placeholder. The solution has no dependency on that file.
- [Theorem A](Mimics/TheoremA.lean) gives the sharp bounds.
  [Theorem B](Mimics/ProjectionLift.lean) uses the projection argument.
- For Theorem C, [SharpRoute](Revision/SharpRoute.lean) supplies the nonperiodic
  test through `Mimics.Rays.proposition_5_2_eighth`. [Limits](Revision/Limits.lean)
  supplies the estimates for the common part. [Route](Revision/Route.lean)
  transfers the test to physical units and applies the equality reduction.
- The older entries named in Supplement S13,
  `Mimics.Rays.proposition_6_1_strong` and `Mimics.classification_110_rays`,
  remain available in [RayClassification](Mimics/RayClassification.lean).
  The periodic entry is `Mimics.classification_110`.
- [Revision](Revision.lean) imports the revision modules, including auxiliary
  results. The derivative example in Proposition 9.2, the stability results,
  the supplementary estimates and numerical examples are outside the single comparison target.

## Reproduction

Use the supplied toolchain and Lake manifest. With access to the pinned dependencies,
run the following in a clean directory on Linux.

```sh
sha256sum --quiet -c SHA256SUMS
lake exe cache get
lake build Work2 Mimics Revision Challenge Solution
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Mimics.lattice_classification
LEAN
lake comparator
```

The last command needs a host that supports Lake's bubblewrap isolation.
The permitted axioms are propext, Classical.choice and Quot.sound. The
[configuration](comparator.json) names the sole theorem to compare. No claim
of external certification for this revision follows from the older registration.

The author used AI assistance for proof development, Lean formalization, review,
computation and English writing. See [NOTICE](NOTICE.md) for provenance and
[LICENSE](LICENSE) for the code license.
