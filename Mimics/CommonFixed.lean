module

public import Mimics.Sample

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern


/-- The background hypotheses of the earlier common-measure argument
are now the original sampling and bandwidth hypotheses. -/
theorem lemma_6_5 {a B : ℝ} {P Q : Measure Counts} {ha : 0 < a}
    (hp : Sampled a P) (hw : a * (1+B) ≤ 1)
    (hc : ∃ μ : Measure Counts, 0 < μ.real Set.univ ∧ ∀ R, FixedClass ha B R → μ ≤ R)
    (hq : IsProbabilityMeasure Q) (hm : Mimic B (fixed ha 0 Q)) : Q = P :=
  common_after_sample hp hw hc ⟨hq,hm⟩

end Mimics.Pattern
