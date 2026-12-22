module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
/-! Independent formulation of the §6.6 measure argument.
P and its observables are parameters. No proof module is imported. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Mimics
variable {Ω : Type*} [MeasurableSpace Ω]

def Solution (P : Measure Ω) (T : Set (Ω → ℂ)) (Q : Measure Ω) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ f ∈ T, Integrable f Q ∧ (∫ x, f x ∂Q) = ∫ x, f x ∂P

/-- A bounded-weight version of the limit proved at the end of §2.2.
The contraction only needs weights between zero and one. -/
def MixingInput (P : Measure Ω) (τ : ℕ → Ω ≃ᵐ Ω) : Prop :=
  ∀ g : Ω → ℝ, Measurable g → (∀ x, g x ∈ Icc (0:ℝ) 1) →
  ∀ s, MeasurableSet s →
    Tendsto (fun n => ∫ x in (τ n) ⁻¹' s, g x ∂P) atTop
      (𝓝 ((∫ x, g x ∂P) * P.real s))

/-- Abstract claim. In Paper I, τ n is the n-step forward shift,
P is the binary sampled law and T is the set of box statistics. -/
def CommonClaim (P : Measure Ω) (T : Set (Ω → ℂ)) (τ : ℕ → Ω ≃ᵐ Ω) : Prop :=
  Solution P T P →
  (∀ n, P.map (τ n).symm = P) →
  (∀ n, ∀ f ∈ T, f ∘ (τ n).symm ∈ T) →
  MixingInput P τ →
  (∃ μ : Measure Ω, 0 < μ.real univ ∧ ∀ R, Solution P T R → μ ≤ R) →
  ∀ Q, Solution P T Q → Q = P

end Mimics
