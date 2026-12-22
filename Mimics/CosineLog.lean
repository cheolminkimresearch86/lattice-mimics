module

public import Mimics.AngleMean

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem unit_root (ha : |a| ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 1 + z^2 = 2*(a:ℂ)*z := by
  have h : 0 ≤ 1-a^2 := by nlinarith [sq_abs a,abs_nonneg a]
  let z : ℂ := ⟨a,√(1-a^2)⟩
  have hn : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change a*a + √(1-a^2)*√(1-a^2) = 1
    rw [Real.mul_self_sqrt h];ring
  refine ⟨z,by nlinarith [norm_nonneg z],?_⟩
  have hh : 0 ≤ 1-a*a := by nlinarith
  apply Complex.ext <;>
    simp only [z,sq,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Complex.re_ofNat,Complex.im_ofNat] <;> nlinarith [Real.sq_sqrt hh]

theorem log_cos_cross (ha : |a| ≤ |b|) (hb : b ≠ 0) :
    AngleMean (fun t => log |a+b*cos t|) (log (|b|/2)) := by
  have h : |-a/b| ≤ 1 := by rw [abs_div,abs_neg];exact (div_le_one (abs_pos.mpr hb)).mpr ha
  obtain ⟨z,hz,he⟩ := unit_root h
  apply log_cos_factor hz.le (by positivity) hb
  intro t
  rw [pair_poly,show (1:ℂ)-2*(cos t:ℂ)*z+z^2 = ((2*(-a/b-cos t):ℝ):ℂ)*z by
    push_cast at he ⊢;linear_combination he]
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have eq : a+b*cos t = -(b/2)*(2*(-a/b-cos t)) := by field_simp;ring
  rw [eq,abs_mul,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem real_factor (hb : b ≠ 0) (hu : 0 < u) (he : 4*u^2-4*a*u+b^2 = 0)
    (hl : |b| ≤ 2*u) : AngleMean (fun t => log |a+b*cos t|) (log u) := by
  let r := -b/(2*u)
  have hz : ‖(r:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,show r = -b/(2*u) from rfl,abs_div,abs_neg,
      abs_of_pos (by positivity : 0 < 2*u)]
    exact (div_le_one (by positivity)).mpr hl
  apply log_cos_factor hz hu hb
  intro t
  rw [pair_poly,show (1:ℂ)-2*(cos t:ℂ)*(r:ℂ)+(r:ℂ)^2 =
      ((1-2*cos t*r+r^2:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,
      ←abs_of_pos hu,←abs_mul]
  congr 1
  unfold r
  field_simp
  linarith

theorem log_cos_clear (ha : |b| < a) (hb : b ≠ 0) :
    AngleMean (fun t => log |a+b*cos t|) (log ((a+√(a^2-b^2))/2)) := by
  have h : 0 < a^2-b^2 := by nlinarith [sq_abs b,abs_nonneg b]
  have hp := sqrt_pos.mpr h
  exact real_factor hb (by linarith [abs_nonneg b])
    (by nlinarith [sq_sqrt h.le]) (by linarith)

end Mimics.Endpoint
