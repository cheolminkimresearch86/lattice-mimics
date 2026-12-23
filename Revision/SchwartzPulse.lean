module
public import Revision.DGap
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Work2 Mimics.HalfTest
open scoped FourierTransform ComplexConjugate ContDiff
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 950000
/- Outer frequency estimates use the modulation calculation of AnchorPulse and AnchorGap. -/
theorem carrier_far {u : ℝ} (hu : 22 ≤ |u|) :
    (∫ y : ℝ, modulation y u * carrierWave y) = 0 := by
  have he : taper (u+20) = 0 := by
    change (↑(cutoff (u+20)):ℂ) = 0
    rw [cutoff.zero_of_le_dist _,Complex.ofReal_zero]
    rw [Real.dist_eq,sub_zero]
    change 2 ≤ _
    rcases le_abs.mp hu with h|h <;> linarith [le_abs_self (u+20), neg_le_abs (u+20)]
  rw [←he,taper_at]
  apply integral_congr_ae
  filter_upwards with y
  rw [carrierWave,←mul_assoc,modulation,modulation,modulation,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem real_far {u : ℝ} (hu : 22 ≤ |u|) :
    (∫ y : ℝ, modulation y u * ((carrierWave y).re:ℂ)) = 0 := by
  have hn : 22 ≤ |-u| := by simpa using hu
  have he (y : ℝ) : modulation y u * ((carrierWave y).re:ℂ) =
      (modulation y u * carrierWave y + conj (modulation y (-u) * carrierWave y)) / 2 := by
    rw [Complex.re_eq_add_conj,map_mul,conjugate_mode]
    ring
  have hi : Integrable (fun y => conj (modulation y (-u) * carrierWave y)) := by
    apply kernel.integrable.norm.mono'
    · unfold carrierWave modulation
      fun_prop
    · exact ae_of_all _ fun y => by simp [carrierWave]
  simp_rw [he]
  rw [integral_div,integral_add (carrier_integrable u) hi,
    integral_conj,carrier_far hu,carrier_far hn,map_zero,add_zero,zero_div]

theorem pulse_far {u : ℝ} (hu : 23 ≤ |u|) :
    (∫ y : ℝ, (Coupling.pulse y:ℂ) * modulation y u) = 0 := by
  have he (y : ℝ) : (Coupling.pulse y:ℂ) * modulation y u = ∫ t, atFrequency u t y ∂bandMeasure := by
    simp only [atFrequency,integral_mul_const,box_modulation,Coupling.pulse,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [←integral_integral_swap (joint_integrable u)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : 22 ≤ |t+u| := by
    rcases le_abs.mp hu with h|h <;> linarith [ht.1,ht.2,le_abs_self (t+u),neg_le_abs (t+u)]
  refine Eq.trans ?_ (real_far hh)
  apply integral_congr_ae
  filter_upwards with y
  rw [atFrequency,←mul_assoc,modulation,modulation,modulation,←Complex.exp_add]
  congr 2
  push_cast
  ring

def raw (x : ℝ) : ℂ := phi x
theorem phi_transform (ξ : ℝ) (h : |ξ| ≤ 12 ∨ 23 ≤ |ξ|) : 𝓕 raw ξ = 0 := by
  have he : (∫ y : ℝ, (Coupling.pulse y:ℂ)*modulation y (-ξ)) = 0 := by
    rcases h with h|h
    · exact Coupling.pulse_gap (by simpa)
    · exact pulse_far (by simpa)
  have H := fourier_mod phi (-ξ)
  rw [neg_neg] at H
  rw [show 𝓕 raw ξ = _ from H]
  simp only [phi,Complex.ofReal_div,div_mul_eq_mul_div,integral_div,he,zero_div]

theorem phi_schwartz : ∃ f : SchwartzMap ℝ ℂ, ⇑f = raw := by
  have hc : HasCompactSupport (𝓕 raw) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -23) (b:=(23:ℝ)))
    intro ξ hξ
    exact abs_le.mp (le_of_not_gt fun h => hξ (phi_transform ξ (.inr h.le)))
  have ht : Continuous raw := Complex.continuous_ofReal.comp
    (Coupling.pulse_cont.div_const _)
  have hs : ContDiff ℝ ∞ (𝓕 raw) := by
    apply Real.contDiff_fourier
    intro k _
    apply ((kernel.integrable_pow_mul volume k).div_const (Coupling.pulse 0)).mono'
    · exact ((continuous_id.norm.pow k).mul ht.norm).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k*‖raw x‖),raw,Complex.norm_real,
      Real.norm_eq_abs (phi x),phi,abs_div,abs_of_pos pulse_origin,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pulse_bound x) (by positivity)) pulse_origin.le
  let F := hc.toSchwartzMap hs
  have hi : Integrable (𝓕 raw) := F.integrable
  have hj : Integrable raw := (Coupling.pulse_int.div_const _).ofReal
  exact ⟨𝓕⁻ F,by rw [SchwartzMap.fourierInv_coe];exact ht.fourierInv_fourier_eq hj hi⟩
end Mimics.Coupling.Derivative
