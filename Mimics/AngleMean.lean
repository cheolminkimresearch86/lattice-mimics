module

public import Mimics.RayDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def AngleMean (f : ℝ → ℝ) (m : ℝ) :=
  IntegrableOn f (Set.Ioo 0 π) ∧ (∫ t in Set.Ioo (0:ℝ) π, f t) = π*m

variable {f g : ℝ → ℝ}

theorem AngleMean.congr (h : AngleMean f a)
    (he : ∀ᵐ t : ℝ, t ∈ Set.Ioo (0:ℝ) π → f t = g t) : AngleMean g a := by
  have hh : f =ᵐ[volume.restrict (Set.Ioo 0 π)] g := (ae_restrict_iff' measurableSet_Ioo).mpr he
  exact ⟨h.1.congr_fun_ae hh,(integral_congr_ae hh).symm.trans h.2⟩

theorem AngleMean.sub (h : AngleMean f a) (k : AngleMean g b) :
    AngleMean (fun t => f t - g t) (a-b) := by
  refine ⟨h.1.sub k.1,?_⟩
  rw [integral_sub h.1 k.1,h.2,k.2,mul_sub]

theorem AngleMean.plus (h : AngleMean f a) (x : ℝ) :
    AngleMean (fun t => x + f t) (x+a) := by
  have hi : IntegrableOn (fun _ => x) (Set.Ioo (0:ℝ) π) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine ⟨hi.add h.1,?_⟩
  rw [integral_add hi h.1,h.2,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,
    sub_zero,max_eq_left pi_pos.le,mul_add]

def distLog (z : ℂ) (t : ℝ) := log ‖circleMap 0 1 t - z‖

theorem reflected_mean {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AngleMean (fun t => distLog z t + distLog z (2*π-t)) 0 := by
  have ht : IntervalIntegrable (distLog z) volume 0 (2*π) :=
    circleIntegrable_log_norm_sub_const (a:=z) (c:=0) 1
  have hh : circleAverage (fun w => log ‖w - z‖) 0 1 = 0 := by
    rcases hz.eq_or_lt with h|h
    · exact circleAverage_log_norm_sub_const₁ h
    · exact circleAverage_log_norm_sub_const₀ h
  rw [circleAverage_def,smul_eq_mul] at hh
  have hp := pi_pos
  have he : (∫ t in (0:ℝ)..(2*π), distLog z t) = 0 :=
    (mul_eq_zero.mp hh).resolve_left (by positivity)
  have h1 : IntervalIntegrable (distLog z) volume 0 π := ht.mono_set (by
    rw [Set.uIcc_of_le hp.le,Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable (distLog z) volume π (2*π) := ht.mono_set (by
    rw [Set.uIcc_of_le (by linarith : π ≤ 2*π),Set.uIcc_of_le (by positivity)]
    exact Set.Icc_subset_Icc hp.le le_rfl)
  have h3 := (h2.comp_sub_left (2*π)).symm
  rw [sub_self,show 2*π-π=π by ring] at h3
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).mp (h1.add h3),?_⟩
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_add h1 h3,intervalIntegral.integral_comp_sub_left,
    sub_zero,show 2*π-π=π by ring,intervalIntegral.integral_add_adjacent_intervals h1 h2,he,mul_zero]

theorem cosine_nonzero (a : ℝ) (hb : b ≠ 0) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo (0:ℝ) π → a+b*cos t ≠ 0 := by
  filter_upwards [cos_fiber (-a/b)] with t ht h hh
  exact ht h ((eq_div_iff hb).mpr (by linarith))

theorem log_cos_factor {z : ℂ} (hz : ‖z‖ ≤ 1) (hu : 0 < u) (hb : b ≠ 0)
    (he : ∀ t, |a+b*cos t| = u * ‖(circleMap 0 1 t - z)*(circleMap 0 1 (2*π-t) - z)‖) :
    AngleMean (fun t => log |a+b*cos t|) (log u) := by
  have hh := (reflected_mean hz).plus (log u)
  rw [add_zero] at hh
  apply hh.congr
  filter_upwards [cosine_nonzero a hb] with t ht h
  have hn := abs_pos.mpr (ht h)
  have h1 := he t
  rw [norm_mul] at h1
  rw [h1] at hn
  have hp := pos_of_mul_pos_right hn hu.le
  have hq := pos_of_mul_pos_left hp (norm_nonneg _)
  have hr := pos_of_mul_pos_right hp (norm_nonneg _)
  rw [h1,log_mul hu.ne' hp.ne',log_mul hq.ne' hr.ne']
  rfl

theorem pair_poly (z : ℂ) (t : ℝ) :
    (circleMap 0 1 t - z)*(circleMap 0 1 (2*π-t) - z) = 1 - 2*(cos t:ℂ)*z+z^2 := by
  rw [circleMap_zero,circleMap_zero,Complex.ofReal_one,one_mul,one_mul]
  apply Complex.ext <;>
    simp only [sq,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.sub_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.re_ofNat,Complex.im_ofNat,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      cos_two_pi_sub,sin_two_pi_sub] <;> nlinarith [sin_sq_add_cos_sq t]

end Mimics.Endpoint
