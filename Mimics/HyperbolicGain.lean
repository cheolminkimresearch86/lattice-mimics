module

public import Mimics.HyperbolicChart

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem log_coth (ht : 0 < t) :
    sinh (log (cosh t / sinh t)) = 1 / sinh (2*t) := by
  have hs := sinh_pos_iff.mpr ht
  have hc := cosh_pos t
  rw [sinh_eq,exp_neg,exp_log (by positivity),sinh_two_mul]
  field_simp
  nlinarith [cosh_sq t]

theorem strip_gain (hr : 0 < R) (hne : s ≠ t) :
    gain R (R*tanh s) (R*tanh t) = log (cosh (|s-t|/2)/sinh (|s-t|/2)) := by
  have hs := cosh_pos s
  have ht := cosh_pos t
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hf : sinh |s-t| = |sinh (s-t)| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hz : sinh (s-t) < 0 := by rw [←sinh_zero]; exact sinh_strictMono (by linarith)
      rw [abs_of_neg (sub_neg.mpr h),sinh_neg,abs_of_neg hz]
    · rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sinh_pos_iff.mpr (sub_pos.mpr h))]
  apply sinh_injective
  rw [gain,sinh_arsinh,sqrt_mul (disk_pos (strip_param hr s)).le,strip_radius hr,
    strip_radius hr,strip_sub, abs_div,abs_mul,abs_of_pos hr,abs_of_pos (mul_pos ht hs),
    log_coth (by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hf]
  field_simp

theorem coord_chart (hy : |y| < R) :
    R*tanh (log (coord R y)) = y := by
  have hr := (abs_nonneg y).trans_lt hy
  have hw := coord_pos hy
  have hd := sub_pos.mpr (abs_lt.mp hy).2
  have hs := coord_sq hy
  have hh : (coord R y)^2 * (R-y) = R+y := (eq_div_iff hd.ne').mp hs
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg,exp_log hw]
  field_simp
  linarith

theorem coord_gain (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    gain R x y = log ((coord R x + coord R y)/|coord R x-coord R y|) := by
  have h1 := coord_pos hx
  have h2 := coord_pos hy
  have he : coord R x ≠ coord R y := by
    intro h
    have hu := coord_chart hx
    rw [h,coord_chart hy] at hu
    exact hne hu.symm
  have h3 := abs_pos.mpr (sub_ne_zero.mpr he)
  have hr := (abs_nonneg x).trans_lt hx
  have ha := coord_sq hx
  have hb := coord_sq hy
  have h4 := sub_pos.mpr (abs_lt.mp hx).2
  have h5 := sub_pos.mpr (abs_lt.mp hy).2
  have hid : 2*R*(x-y)=(R-x)*(R-y)*(coord R x+coord R y)*(coord R x-coord R y) := by
    rw [mul_assoc ((R-x)*(R-y)),←sq_sub_sq,ha,hb]
    field_simp;ring
  have hd : 2*R*|x-y|=(R-x)*(R-y)*(coord R x+coord R y)*|coord R x-coord R y| := by
    have hu := congrArg abs hid
    rwa [abs_mul,abs_of_pos (show 0 < 2*R by positivity),abs_mul,abs_of_pos (mul_pos (mul_pos h4 h5) (add_pos h1 h2))] at hu
  apply sinh_injective
  rw [gain,sinh_arsinh,sqrt_mul (disk_pos hx).le,coord_rad hx,coord_rad hy,
    sinh_eq,exp_neg,exp_log (by positivity)]
  have hu := abs_pos.mpr (sub_ne_zero.mpr hne)
  field_simp
  rw [sq_abs]
  linear_combination -2 * coord R x * coord R y * hd

end Mimics.Endpoint
