module

public import Mimics.Targets
public import Mathlib.Probability.Independence.Integration

@[expose] public section
/-! Independent specifications for the full-sample and independent-sum parts
of Lemma 2.2. The t < L statement is separate. -/
open MeasureTheory Set ProbabilityTheory
open scoped Matrix
namespace Mimics

def BoundedDifference {ι : Type} [DecidableEq ι] (c : ι → ℝ) (f : Finset ι → ℝ) : Prop :=
  ∀ t : Finset ι, ∀ j ∉ t, |f (insert j t) - f t| ≤ c j

def ProjectionBoundGoal : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℂ), Vᴴ * V = 1 →
  ∀ p : Finset ι → ℝ, (∀ S, S.card ≠ Fintype.card κ → p S = 0) →
  (∀ (S : Finset ι) (e : S ≃ κ), p S = ‖(V.submatrix Subtype.val e).det‖ ^ 2) →
  ∀ (f : Finset ι → ℝ) c, BoundedDifference c f → 0 < ∑ j,c j^2 → ∀ u : ℝ, 0 < u →
    (∑ t with u < |f t - ∑ x, p x * f x|, p t) ≤
      2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2))

def LocalBoundGoal : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∀ P, Sampled a P →
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℤ), Function.Injective s →
  ∀ (f : Finset ι → ℝ) c, BoundedDifference c f → 0 < ∑ j,c j^2 →
    ∀ u : ℝ, 0 < u →
    let g (N : Counts) := f (Finset.univ.filter (fun j => N (s j) = 1))
    P.real {N | u < |g N - ∫ y, g y ∂P|} ≤ 2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2))

def IndependentBoundGoal : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (a b : ι → ℝ), iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
    (∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i)) → 0 < ∑ i,(b i-a i)^2 → ∀ u : ℝ, 0 < u →
    μ.real {x | u < |(∑ i, X i x) - ∫ y, ∑ i, X i y ∂μ|} ≤
      2*Real.exp (-2*u^2/(∑ i,(b i-a i)^2))

end Mimics
