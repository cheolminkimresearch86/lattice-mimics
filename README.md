# Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process

**Cheolmin Kim · Independent Researcher · v1.0.1 · 22 December 2026**

[Read the paper](paper/Lattice_Mimics_Paper_I_v1.0.1.pdf) · [Browse the Lean statements](Mimics/Targets.lean) · [Find a proof](THEOREMS.md) · [Check the evidence](VERIFICATION.md)

How much of the sine process can a point process on a lattice reproduce? We require agreement of factorial statistics at all orders against tests in an open Fourier box. Two thresholds govern the answer.

| Question | Result |
| --- | --- |
| Can a common lattice of spacing $a$ match bandwidth $B$? | Exactly when $a(1+B) \leq 1$. A prescribed open hole has sharp maximum length $1/(1+B)$. |
| Can a site carry multiple points? | If $aB < h(a)$, a shift-ergodic example has counts bounded by two and strictly positive ordered contact. |
| What happens at equality? | In the existence region, $aB \geq h(a)$ forces the reference count law on specified grids, for physically stationary common-grid mimics and for independent offsets. |

Here $a,B>0$ and $h(a)=(1-\rho(a))/2$. The rate $\rho(a)$ counts odd gaps per lattice site under the sampled reference law. The fixed-grid uniqueness theorem requires neither stationarity nor an occupancy bound.

**Scope.** Proposition 9.1 constructs a simple mimic with uniform phase, unit intensity and a different count marginal. Its phase and counts are dependent. The possibility of multiple occupancy at the threshold with general nonstationary dependent phases remains open.

## Read or reproduce

- [Manuscript source](paper/Lattice_Mimics_Paper_I_v1.0.1.tex) and [Appendix A computation](paper/vacancy.py)
- [The combined theorem](Mimics/Correspondence15.lean#L15) and [the proof at equality](Mimics/DyadicEndpoint.lean)
- [25 numbered statements](THEOREMS.md) and [3,150 selected declarations](verification/RootIndex.tsv)
- [Checker records](verification/logs/) and [reproduction instructions](VERIFICATION.md)

From the repository root, verify the archived evidence with Python 3.11 or later.

~~~sh
python3 scripts/verify.py
~~~

To build the Lean sources with the pinned toolchain and dependencies, use a clean checkout with elan installed.

~~~sh
lake exe cache get
lake build
lake env lean checks/Reader15.lean
~~~

The formal development uses Lean 4.36.0 and Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The only axioms reached are propext, Classical.choice and Quot.sound. Appendix B describes alternative arguments and their scope.

## Citation and reuse

Kim, Cheolmin (2026). *Existence and Multiplicity Thresholds for Lattice Mimics of the Sine Process*, v1.0.1. Manuscript with Lean 4 formalization.

[Citation metadata](CITATION.cff) · [License scope](LICENSE.md) · [Attribution and AI disclosure](NOTICE.md) · [File digests](SHA256SUMS)
