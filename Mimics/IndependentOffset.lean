module

public import Mimics.IndependentMean
public import Mimics.DefectRegular
public import Mimics.StationaryPhase

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open scoped ENNReal
variable {a B : ℝ} {r : ℕ} {ha : 0 < a}
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {Q : Measure Counts} [IsProbabilityMeasure Q]

theorem independent_component (d : Frame B r (ν.prod Q) (seen ha)) (hν : OnUnit ν)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) (x : ℝ) :
    L (defect ha (ν.prod Q) F (a*x)) = 0 := by
  refine average_injective hν (component_regular d (unit_prod hν Q) hf L hL) ?_ x
  intro u
  obtain ⟨hi,he⟩ := averaged_error d hf u
  rw [L.integral_comp_comm hi,he,map_zero]

theorem independent_zero (d : Frame B r (ν.prod Q) (seen ha)) (hν : OnUnit ν)
    {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t : ℝ) :
    defect ha (ν.prod Q) F t = 0 := by
  have hh (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      L (defect ha (ν.prod Q) F t) = 0 := by
    simpa only [mul_div_cancel₀ t ha.ne'] using independent_component d hν hf L hL (t/a)
  exact Complex.ext (hh Complex.reCLM Complex.abs_re_le_norm) (hh Complex.imCLM Complex.abs_im_le_norm)

theorem stationary_zero {J : Measure Joint} [IsProbabilityMeasure J]
    (d : Frame B r J (seen ha)) (d₁ : Frame B 1 J (seen ha)) (hj : unitPh J)
    (hs : Invariant (physical ha J)) {F : SchwartzMap (Coordinates r) ℂ} (hf : Box B F) (t : ℝ) :
    defect ha J F t = 0 := by
  have he := stationary_phase d₁ hj hs
  have : IsProbabilityMeasure (J.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let _ := uniform_phase.1
  rw [he]
  apply independent_zero _ uniform_phase.2 hf
  rw [← he]
  exact d

end Mimics.Alignment
