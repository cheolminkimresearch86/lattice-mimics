module

public import Mimics.ConcentrationSpec

@[expose] public section
open MeasureTheory Set
open scoped Matrix
namespace Mimics

def UniformTailGoal : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℂ), Vᴴ * V = 1 →
  ∀ p : Finset ι → ℝ, (∀ S, S.card ≠ Fintype.card κ → p S = 0) →
  (∀ (S : Finset ι) (e : S ≃ κ), p S = ‖(V.submatrix Subtype.val e).det‖ ^ 2) →
  ∀ t ≤ Fintype.card κ, ∀ q : Finset ι → ℝ,
  (∀ T, q T = ∑ S, p S * (if T ⊆ S ∧ T.card = t then 1/(S.card.choose t : ℝ) else 0)) →
  (∀ T, 0 ≤ q T) ∧ (∑ T, q T) = 1 ∧
  ∀ (f : Finset ι → ℝ) c, BoundedDifference c f →
    ((∑ j,c j^2) = 0 → ∀ T, f T = ∑ S, q S * f S) ∧
    (0 < ∑ j,c j^2 → ∀ u : ℝ, 0 < u →
      (∑ T with u < |f T - ∑ S, q S * f S|, q T) ≤
        2 * Real.exp (-(u^2)/(2 * ∑ j,c j^2)))

def ConstantGoal : Prop :=
  (∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ (f : Finset ι → ℝ) c,
    BoundedDifference c f → ∑ j,c j^2 = 0 → ∀ T, f T = f ∅) ∧
  (∀ {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (a b : ι → ℝ), (∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i)) →
    ∑ i,(b i-a i)^2 = 0 → ∀ᵐ x ∂μ, (∑ i, X i x) = ∑ i,a i)

end Mimics
