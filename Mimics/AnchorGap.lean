module

public import Mimics.AnchorPulse

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Work2 HalfTest
open scoped ComplexConjugate

theorem conjugate_mode (y u : ℝ) : conj (modulation y (-u)) = modulation y u := by
  rw [modulation,modulation,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem real_gap {u : ℝ} (hu : |u| ≤ 13) :
    (∫ y : ℝ, modulation y u * ((carrierWave y).re:ℂ)) = 0 := by
  have hn : |-u| ≤ 13 := by simpa using hu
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
    integral_conj,carrier_high hu,carrier_high hn,map_zero,add_zero,zero_div]

def atFrequency (u t y : ℝ) :=
  modulation t y * (modulation y u * ((carrierWave y).re:ℂ))

theorem joint_integrable (u : ℝ) :
    Integrable (Function.uncurry (atFrequency u)) (bandMeasure.prod volume) := by
  have hm : Continuous (Function.uncurry (atFrequency u)) := by
    unfold Function.uncurry atFrequency carrierWave modulation
    fun_prop
  apply ((integrable_const (1:ℝ) (μ:=bandMeasure)).mul_prod
    (kernel.integrable (μ:=volume)).norm).mono' hm.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry,atFrequency,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_modulation,one_mul]
  exact (Complex.abs_re_le_norm _).trans (by simp [carrierWave])

theorem pulse_gap {u : ℝ} (hu : |u| ≤ 12) :
    (∫ y : ℝ, (pulse y:ℂ) * modulation y u) = 0 := by
  have he (y : ℝ) : (pulse y:ℂ) * modulation y u = ∫ t, atFrequency u t y ∂bandMeasure := by
    simp only [atFrequency,integral_mul_const,box_modulation,pulse,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [←integral_integral_swap (joint_integrable u)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : |t+u| ≤ 13 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  refine Eq.trans ?_ (real_gap hh)
  apply integral_congr_ae
  filter_upwards with y
  rw [atFrequency,←mul_assoc,modulation,modulation,modulation,←Complex.exp_add]
  congr 2
  push_cast
  ring

end Mimics.Coupling
