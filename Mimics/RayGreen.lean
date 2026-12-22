module

public import Mimics.CosineLog

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def gain (R x y : ℝ) := arsinh (√((R^2-x^2)*(R^2-y^2))/(R*|x-y|))

def amp (R x y : ℝ) := R^2-x*y
def osc (R x y : ℝ) := R*(x-y)

theorem discriminant (R x y : ℝ) :
    amp R x y ^ 2 - osc R x y ^ 2 = (R^2-x^2)*(R^2-y^2) := by
  unfold amp osc;ring

theorem amp_pos (hx : |x| < R) (hy : |y| < R) : 0 < amp R x y := by
  unfold amp
  nlinarith [disk_pos hx,disk_pos hy,sq_nonneg (x-y)]

theorem amp_gt (hx : |x| < R) (hy : |y| < R) : |osc R x y| < amp R x y := by
  have hh := mul_pos (disk_pos hx) (disk_pos hy)
  rw [←discriminant] at hh
  nlinarith [amp_pos hx hy,sq_abs (osc R x y),abs_nonneg (osc R x y)]

theorem amp_lt (hx : R < |x|) (hy : |y| < R) : |amp R x y| ≤ |osc R x y| := by
  have hh : R^2-x^2 < 0 := by nlinarith [abs_nonneg y,sq_abs x]
  have hd := mul_neg_of_neg_of_pos hh (disk_pos hy)
  rw [←discriminant] at hd
  nlinarith [sq_abs (osc R x y),sq_abs (amp R x y),abs_nonneg (osc R x y)]

theorem exp_gain (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    exp (gain R x y) = (amp R x y+√((R^2-x^2)*(R^2-y^2)))/(R*|x-y|) := by
  have hr := (abs_nonneg y).trans_lt hy
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ht := mul_pos (disk_pos hx) (disk_pos hy)
  rw [gain,exp_arsinh,div_pow,sq_sqrt ht.le]
  have he : 1 + (R^2-x^2)*(R^2-y^2)/(R*|x-y|)^2 = amp R x y ^ 2/(R*|x-y|)^2 := by
    field_simp
    rw [sq_abs,←discriminant,osc];ring
  rw [he,sqrt_div (sq_nonneg _),sqrt_sq (amp_pos hx hy).le,sqrt_sq (by positivity)]
  ring

theorem green_log (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    log ((amp R x y+√(amp R x y ^ 2 - osc R x y ^ 2))/2) =
      log |x-y| + log (R/2) + gain R x y := by
  have hr := (abs_nonneg y).trans_lt hy
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hu := amp_pos hx hy
  apply Real.exp_injective
  rw [exp_log (by positivity),exp_add,exp_add,exp_log hd,exp_log (by positivity),
    exp_gain hx hy hne,discriminant]
  field_simp

theorem ray_num (hy : |y| < R) (hx : |x| ≠ R) (hne : x ≠ y) :
    AngleMean (fun t => log |amp R x y + osc R x y * cos t|)
      (log |x-y| + log (R/2) + if |x| < R then gain R x y else 0) := by
  have hr := (abs_nonneg y).trans_lt hy
  have hb : osc R x y ≠ 0 := mul_ne_zero hr.ne' (sub_ne_zero.mpr hne)
  rcases lt_or_gt_of_ne hx with h|h
  · rw [ite_eq_left h,←green_log h hy hne]
    exact log_cos_clear (amp_gt h hy) hb
  · rw [ite_eq_right h.not_gt,add_zero]
    have he := log_cos_cross (amp_lt h hy) hb
    rw [osc,abs_mul,abs_of_pos hr,show R*|x-y|/2 = |x-y| *(R/2) by ring,
      log_mul (abs_pos.mpr (sub_ne_zero.mpr hne)).ne' (by positivity)] at he
    exact he

end Mimics.Endpoint
