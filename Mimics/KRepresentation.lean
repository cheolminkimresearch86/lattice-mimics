module

public import Mimics.KAverage

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.HalfTest
set_option maxHeartbeats 800000

open Work2 (modulation norm_modulation)
variable {r : ℕ}

def plane (x ξ : Coordinates r) := wave (∑ i, ξ i * x i)

theorem plane_norm (x ξ : Coordinates r) : ‖plane x ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem plane_shift (x ξ : Coordinates r) (c u : ℝ) :
    plane (x + fun _ => u*c) ξ = plane x ξ * modulation u (c * total ξ) := by
  simp only [plane,wave,total,modulation,Pi.add_apply,mul_add,sum_add_distrib,←sum_mul]
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem inverse_formula (F : Test r) (x : Coordinates r) :
    F x = ∫ ξ, plane x ξ * fourier F ξ := inversion F x

theorem average_formula (F : Test r) (c : ℝ) (x : Coordinates r) :
    average c F x = ∫ u : ℝ, kernel u * F (x + fun _ => u*c) := by
  let G (ξ : Coordinates r) (u : ℝ) :=
    plane x ξ * (modulation u (c * total ξ) * kernel u) * fourier F ξ
  have hm : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G plane wave total modulation
    rw [←spectrum_eq]
    fun_prop
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h := ((spectrum r F).integrable (μ:=volume)).norm.mul_prod (kernel.integrable (μ:=volume)).norm
    rw [spectrum_eq] at h
    refine h.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,G,norm_mul,norm_modulation,plane_norm,one_mul]
    exact (mul_comm _ _).le
  calc
    _ = ∫ ξ, ∫ u, G ξ u := by
      rw [inverse_formula (average c F)]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [average_spectrum,taper_at]
      simp only [G,integral_mul_const,integral_const_mul]
      ring
    _ = ∫ u, ∫ ξ, G ξ u := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [inverse_formula,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [plane_shift]
      unfold G
      ring

theorem kernel_int (F : Test r) (x : Coordinates r) (c t : ℝ) :
    Integrable (fun u : ℝ => kernel u * F (x + fun _ => u*c + t)) := by
  refine (kernel.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)).mono'
    (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_le_seminorm ℝ _) (norm_nonneg _)

theorem difference_formula (F : Test r) (t c : ℝ) (hc : c ≠ 0) (x : Coordinates r) :
    average c (translated F (fun _ => t) - F) x =
      ∫ u : ℝ, (kernel (u-t/c)-kernel u) * F (x + fun _ => u*c) := by
  let v (u : ℝ) := F (x + fun _ => u*c)
  let w (u : ℝ) := F (x + fun _ => u*c+t)
  have he (u : ℝ) : translated F (fun _ => t) (x + fun _ => u*c) = w u := by
    simp only [w,translated_apply,add_assoc]
    rfl
  have hi : Integrable (fun u : ℝ => kernel u * v u) := by
    simpa only [add_zero] using kernel_int F x c 0
  rw [average_formula]
  simp only [sub_apply,he,mul_sub]
  rw [integral_sub (kernel_int F x c t) hi,←integral_add_right_eq_self
    (fun u : ℝ => kernel u * w u) (-(t/c))]
  have hv (u : ℝ) : w (u - t/c) = v u := by
    unfold v w
    rw [show (u - t/c)*c+t = u*c by field_simp;ring]
  simp only [hv,←sub_eq_add_neg,sub_mul]
  have hk : Integrable (fun u : ℝ => kernel (u-t/c) * v u) := by
    have hx : Integrable (fun u : ℝ => kernel u * w u) := kernel_int F x c t
    simpa only [hv,←sub_eq_add_neg] using hx.comp_add_right (-(t/c))
  exact (integral_sub hk hi).symm

end Mimics.HalfTest
