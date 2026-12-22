module

public import Mimics.Balayage
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem gain_nonneg (hr : 0 ≤ R) (x y : ℝ) : 0 ≤ gain R x y :=
  arsinh_nonneg_iff.mpr (by positivity)

theorem gain_swap (R x y : ℝ) : gain R x y = gain R y x := by
  rw [gain,gain,abs_sub_comm,mul_comm (R^2-x^2)]

theorem gain_log (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    gain R x y = log (R^2-x*y+√(R^2-x^2)*√(R^2-y^2)) - log R - log (x-y) := by
  have hr := (abs_nonneg x).trans_lt hx
  have h0 := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hu : 0 < R^2-x*y+√(R^2-x^2)*√(R^2-y^2) := add_pos_of_pos_of_nonneg (amp_pos hx hy) (by positivity)
  rw [←log_exp (gain R x y),exp_gain hx hy hne,amp,sqrt_mul (disk_pos hx).le,
    log_div hu.ne' (by positivity),
    log_mul hr.ne' h0.ne',log_abs]
  ring

theorem disk_deriv (hy : |y| < R) :
    HasDerivAt (fun y => √(R^2-y^2)) (-y/√(R^2-y^2)) y := by
  have h := ((hasDerivAt_id' y).pow 2).const_sub (R^2)
  convert h.sqrt (disk_pos hy).ne' using 1
  simp only [Pi.pow_apply]
  ring

theorem kernel_deriv (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    HasDerivAt (gain R x) (√(R^2-x^2)/(√(R^2-y^2)*(x-y))) y := by
  have ht := sub_ne_zero.mpr hne
  have hd := disk_pos hy
  have hs := Real.sqrt_pos.mpr hd
  have hh : 0 < R^2-x*y+√(R^2-x^2)*√(R^2-y^2) :=
    add_pos_of_pos_of_nonneg (amp_pos hx hy) (by positivity)
  have h1 := ((hasDerivAt_id' y).const_mul x).const_sub (R^2)
  have h2 := (h1.add ((disk_deriv hy).const_mul (√(R^2-x^2)))).log hh.ne'
  have h3 := (h2.sub_const (log R)).sub (((hasDerivAt_id' y).const_sub x).log ht)
  have he : gain R x =ᶠ[𝓝 y]
      fun z => log (R^2-x*z+√(R^2-x^2)*√(R^2-z^2)) - log R - log (x-z) := by
    filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy),
      eventually_ne_nhds hne.symm] with z hz ht'
    exact gain_log hx hz ht'.symm
  convert h3.congr_of_eventuallyEq he using 1
  simp only [Pi.add_apply]
  field_simp
  ring_nf
  rw [sq_sqrt hd.le,sq_sqrt (disk_pos hx).le]
  ring

theorem kernel_deriv_id (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    (y-x)*deriv (gain R x) y = -√(R^2-x^2)/√(R^2-y^2) := by
  rw [(kernel_deriv hx hy hne).deriv,←neg_sub x y]
  have hh := sub_ne_zero.mpr hne
  field_simp

end Mimics.Endpoint
