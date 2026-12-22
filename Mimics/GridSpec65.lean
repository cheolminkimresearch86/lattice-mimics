module

public import Mimics.Spec65
public import Mimics.Targets

@[expose] public section
/-! Grid version of the terminal claim. Only definitions are imported. -/
noncomputable section
open MeasureTheory Set
namespace Mimics

def translateIndices (k : ℤ) : Counts ≃ᵐ Counts where
  toFun := shift k
  invFun := shift (-k)
  left_inv N := by funext j; simp [shift]
  right_inv N := by funext j; simp [shift]
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

def FixedClass {a : ℝ} (ha : 0 < a) (B : ℝ) (Q : Measure Counts) : Prop :=
  IsProbabilityMeasure Q ∧ Mimic B (fixed ha 0 Q)

/-- The first three premises are earlier inputs (sampling, mixing,
and closure under integer translations). The fourth is the common part.
This proposition says nothing about how those four facts are obtained. -/
def GridClaim65 {a : ℝ} (ha : 0 < a) (B : ℝ) (P : Measure Counts) : Prop :=
  FixedClass ha B P →
  MixingInput P (fun n : ℕ => translateIndices (n : ℤ)) →
  (∀ R, FixedClass ha B R → ∀ k, FixedClass ha B (R.map (shift k))) →
  (∃ μ : Measure Counts, 0 < μ.real univ ∧ ∀ R, FixedClass ha B R → μ ≤ R) →
  ∀ Q, FixedClass ha B Q → Q = P

end Mimics
