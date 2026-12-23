module
public import Revision.Route
public import Mimics.MarkedIdentity
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Mimics.Paper
open Pattern
variable {a B : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}

/-- The two Fourier hypotheses are on the index line. The quotient is used per retained label. -/
theorem retained_index [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : 0 < B) (hp : Mimic B (fixed ha 0 P)) (hq : Mimic B (fixed ha 0 Q))
    (hμ : Fair μ) (χ F : SchwartzMap ℝ ℂ)
    (hr : ∀ x, (χ x).im = 0) (hr' : ∀ x, (F x).im = 0)
    (hb : ∃ d < a*B, tsupport (𝓕 (χ : ℝ → ℂ)) ⊆ Icc (-d) d)
    (hf : ∃ d < a*B, tsupport (𝓕 (F : ℝ → ℂ)) ⊆ Icc (-d) d)
    (hc : ProbCut (fun i => (χ i).re)) (hn : ∀ i : ℤ, 0 ≤ (F i).re) (k : ℕ) :
    Same (retained P μ (fun i => (χ i).re)) (retained Q μ (fun i => (χ i).re))
      (marked k (fun i => (F i).re / (χ i).re)) :=
  lemma_6_2 hB hp hq hμ hc (index_band ha hr hb) hn (index_band ha hr' hf) k
end Mimics.Paper
