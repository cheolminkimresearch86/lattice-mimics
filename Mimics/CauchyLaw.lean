module

public import Mimics.CauchyJacobian

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem cauchy_fold (hy : |y| < R) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s, ENNReal.ofReal (cDensity R y s) * f (cMap R s)) =
    ∫⁻ z in rays R, ENNReal.ofReal (omegaD R y z) * f z := by
  have hr := (abs_nonneg y).trans_lt hy
  rw [even_area (f:=fun s => ENNReal.ofReal (cDensity R y s) * f (cMap R s))
    (by intro s;simp [cMap,cDensity]),←cMap_exact hr,
    lintegral_image_eq_lintegral_abs_deriv_mul halfAxis_meas (fun _ hs => cMap_deriv hs R)
      (cMap_inj hr)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem halfAxis_meas] with s hs
  have hw := coord_pos hy
  have hn : 0 ≤ cDensity R y s := by unfold cDensity;positivity
  rw [←mul_assoc,←ENNReal.ofReal_mul (abs_nonneg _),cJacobian hy hs,ENNReal.ofReal_add hn hn,add_mul]

theorem cauchy_push (hy : |y| < R) : (cLaw R y).map (cMap R) = sweep R y := by
  ext E hE
  have hm := cMap_meas R
  rw [Measure.map_apply hm hE,cLaw,withDensity_apply _ (hE.preimage hm),sweep,withDensity_apply _ hE,
    ←lintegral_indicator (hE.preimage hm),←lintegral_indicator hE]
  convert cauchy_fold hy (E.indicator fun _ => 1) using 1
  · apply lintegral_congr
    intro s
    by_cases hs : cMap R s ∈ E <;> simp [Set.indicator,hs]
  · apply lintegral_congr
    intro z
    by_cases hz : z ∈ E <;> simp [Set.indicator,hz]

theorem cauchy_probability (hy : |y| < R) : IsProbabilityMeasure (cLaw R y) := by
  have := sweep_prob hy
  have hh := congrArg (fun μ : Measure ℝ => μ Set.univ) (cauchy_push hy)
  simp only [Measure.map_apply (cMap_meas R) MeasurableSet.univ,Set.preimage_univ,measure_univ] at hh
  exact ⟨hh⟩

end Mimics.Endpoint
