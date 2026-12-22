module

public import Mimics.KRepresentation
public import Mimics.DiagonalSinc

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Work2 HalfTest
open scoped FourierTransform ComplexConjugate

def carrierWave (y : ℝ) := modulation y 20 * kernel y
def pulse (y : ℝ) := sineKernel y * (carrierWave y).re

theorem carrier_cont : Continuous carrierWave := by
  unfold carrierWave modulation
  fun_prop

theorem pulse_cont : Continuous pulse := continuous_sineKernel.mul (Complex.continuous_re.comp carrier_cont)

theorem pulse_bound (y : ℝ) : |pulse y| ≤ ‖kernel y‖ := by
  rw [pulse,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_sineKernel_le_one _)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  simp [carrierWave]

theorem pulse_int : Integrable pulse := by
  apply kernel.integrable.norm.mono' pulse_cont.aestronglyMeasurable
  exact ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (pulse_bound y)

theorem pulse_origin : 0 < pulse 0 := by
  have he : kernel 0 = ∫ x, taper x := by
    rw [kernel,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    simp
  simp only [pulse,carrierWave,modulation,sineKernel_zero,he,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul]
  change 0 < RCLike.re (∫ x, taper x)
  rw [←integral_re taper.integrable]
  change 0 < ∫ x : ℝ, cutoff x
  exact cutoff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    cutoff.hasCompactSupport (fun _ => cutoff.nonneg)
    (show cutoff 0 ≠ 0 by rw [cutoff.eventuallyEq_one.eq_of_nhds];exact one_ne_zero)

theorem pulse_integer {i : ℤ} (hi : i ≠ 0) : pulse i = 0 := by
  rw [pulse,sineKernel_int,ite_eq_right hi,zero_mul]

theorem weighted_int (n : ℕ) : Integrable (fun y : ℝ => (1+‖y‖)^n * |pulse y|) := by
  have he : (fun y : ℝ => (1+‖y‖)^n * ‖kernel y‖) =
      fun y => ∑ k ∈ range (n+1), (‖y‖^k * ‖kernel y‖) * (n.choose k:ℝ) := by
    funext y
    rw [add_comm,add_pow,sum_mul]
    simp only [one_pow,mul_one]
    exact sum_congr rfl fun k _ => mul_right_comm _ _ _
  have hh : Integrable (fun y : ℝ => (1+‖y‖)^n * ‖kernel y‖) := by
    rw [he]
    exact integrable_finsetSum _ fun k _ => (kernel.integrable_pow_mul volume k).mul_const _
  apply hh.mono' ((by fun_prop : Continuous (fun y : ℝ => (1+‖y‖)^n)).mul
    pulse_cont.abs).aestronglyMeasurable
  filter_upwards with y
  rw [Pi.mul_apply,Real.norm_of_nonneg (show 0 ≤ (1+‖y‖)^n * |pulse y| by positivity)]
  exact mul_le_mul_of_nonneg_left (pulse_bound y) (by positivity)

theorem carrier_integrable (u : ℝ) : Integrable (fun y => modulation y u * carrierWave y) := by
  apply kernel.integrable.norm.mono'
  · exact ((show Continuous (fun y => modulation y u) by unfold modulation;fun_prop).mul
      carrier_cont).aestronglyMeasurable
  · exact ae_of_all _ fun y => by simp [carrierWave]

theorem carrier_high {u : ℝ} (hu : |u| ≤ 13) :
    (∫ y : ℝ, modulation y u * carrierWave y) = 0 := by
  have he : taper (u+20) = 0 := by
    change (↑(cutoff (u+20)):ℂ) = 0
    rw [cutoff.zero_of_le_dist _,Complex.ofReal_zero]
    rw [Real.dist_eq,sub_zero]
    change 2 ≤ _
    linarith [(abs_le.mp hu).1,le_abs_self (u+20)]
  rw [←he,taper_at]
  apply integral_congr_ae
  filter_upwards with y
  rw [carrierWave,←mul_assoc,modulation,modulation,modulation,←Complex.exp_add]
  congr 2
  push_cast
  ring

end Mimics.Coupling
