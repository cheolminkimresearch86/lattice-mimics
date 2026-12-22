module

public import Mimics.AlignmentCovariance

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Config} {r : ℕ} {a B : ℝ}

def besselCost (a : ℝ) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :=
  rowCost a g F * weightMass

theorem besselCost_nn (a : ℝ) (g : Envelope B 1) (F : SchwartzMap (Coordinates r) ℂ) :
    0 ≤ besselCost a g F := mul_nonneg (rowCost_nn _ _ _) (tsum_nonneg weight_nn)

theorem any_multiplier (hX : Measurable X) (ha : 0 < a) (hB : 0 < B) (hr : 0 < r)
    (h : AtOrder B (P.map X) r) (h2 : AtOrder B (P.map X) (r+r)) (g : Envelope B 1)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (s : ℝ)
    {H : Ω → ℂ} (hH : MemLp H 2 P) :
    Summable (fun i => ‖∫ ω, H ω * centered F (loc a s i) (X ω) ∂P‖^2) ∧
    (∑' i, ‖∫ ω, H ω * centered F (loc a s i) (X ω) ∂P‖^2)
      ≤ besselCost a g F * ∫ ω, ‖H ω‖^2 ∂P := by
  have hp : MeasurePreserving X P (P.map X) := ⟨hX,rfl⟩
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let Z := fun i => centered F (loc a s i)
  have hl (i) : MemLp (Z i) 2 (P.map X) := centered_L2 hB hr h h2 F _
  apply bessel_integral (rowCost_nn a g F) (fun i => (hl i).comp_measurePreserving hp) _ hH
  intro i j
  have hm : Integrable (fun C => Z i C * conj (Z j C)) (P.map X) :=
    (hl i).integrable_mul (hl j).star
  have hu := spaced_covariance ha hB hr h h2 g hf s i j
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable] at hu
  exact hu

end Mimics.Alignment
