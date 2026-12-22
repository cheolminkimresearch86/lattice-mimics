module

public import Mimics.KReadout

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] (a b : ι → ℝ) {X : Measure Config}

theorem char_limit (h : KLaw X) (L : StrongDual ℝ (ι → ℝ)) :
    Tendsto (fun n => ∫ C, Complex.exp (Complex.I * (obs (sequenceProbe a b L n) C:ℂ)) ∂X)
    atTop (𝓝 (charFunDual (X.map (readout a b)) L)) := by
  let _ := h.1
  rw [charFunDual_apply,integral_map (readout_meas a b).aemeasurable (by fun_prop)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    exact (show Continuous (fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))) by fun_prop
      ).comp_aestronglyMeasurable (obs_int h _).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with C
    rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with C
    apply tendsto_const_nhds.congr'
    filter_upwards [readout_eventually a b L C] with n hn
    rw [hn,mul_comm]

theorem joint_windows (h : KLaw X) (w : ℝ) :
    (X.map (move w)).map (readout a b) = X.map (readout a b) := by
  let _ := h.1
  apply Measure.ext_of_charFunDual
  funext L
  have h' := char_limit a b (moved_K h w) L
  simp_rw [obs_char h w] at h'
  exact tendsto_nhds_unique h' (char_limit a b h L)

end Mimics.HalfTest
