module

public import Mimics.LineSquares

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Tail
open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {J : Measure Joint} [IsProbabilityMeasure J]
  {ha : 0 < a}

theorem component_regular (d : Frame B r J (seen ha)) (hj : unitPh J)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    Regular (fun x => L (defect ha J F (a*x))) := by
  obtain ⟨_,g,_⟩ := envelope_exists d.band 1
  have hc := defect_continuous d hj F
  refine samples_regular (C := alignCost a g F) (by fun_prop) ?_
  intro x I
  refine le_trans (sum_le_sum ?_) (aligned_finite d hj g hf (-(a*x)) I)
  intro i _
  rw [show a*(x + -(i:ℝ)) = loc a (-(a*x)) i by unfold loc;ring,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2

end Mimics.Alignment
