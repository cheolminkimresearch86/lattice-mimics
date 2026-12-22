module

public import Mimics.KernelDerivative
public import Mimics.CauchyLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

theorem strip_param (hr : 0 < R) (t : ℝ) : |R*tanh t| < R := by
  rw [abs_mul,abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (abs_tanh_lt_one t)

theorem coord_exp (hr : 0 < R) (t : ℝ) : coord R (R*tanh t) = exp t := by
  have hh := coord_sq (strip_param hr t)
  have hp := cosh_pos t
  have h1 : R+R*tanh t= R*exp t/cosh t := by
    rw [tanh_eq_sinh_div_cosh,←cosh_add_sinh];field_simp
  have h2 : R-R*tanh t= R*exp (-t)/cosh t := by
    rw [tanh_eq_sinh_div_cosh,←cosh_sub_sinh];field_simp
  rw [h1,h2,exp_neg] at hh
  have he := exp_pos t
  have hu : coord R (R*tanh t)^2 = exp t ^ 2 := by rw [hh];field_simp
  nlinarith [coord_pos (strip_param hr t)]

theorem strip_radius (hr : 0 < R) (t : ℝ) :
    √(R^2-(R*tanh t)^2) = R/cosh t := by
  have hp := cosh_pos t
  rw [←Real.sqrt_sq (show 0 ≤ R/cosh t by positivity)]
  congr 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [cosh_sq t]

theorem strip_sub (R t s : ℝ) :
    R*tanh t-R*tanh s = R*sinh (t-s)/(cosh s*cosh t) := by
  have ht := cosh_pos t
  have hs := cosh_pos s
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,sinh_sub]
  field_simp

theorem strip_deriv (R t : ℝ) :
    HasDerivAt (fun u => R*tanh u) (R/cosh t ^ 2) t := by
  have hp := cosh_pos t
  simp_rw [tanh_eq_sinh_div_cosh]
  convert (((hasDerivAt_sinh t).div (hasDerivAt_cosh t) hp.ne').const_mul R) using 1
  rw [←sq,←sq,cosh_sq_sub_sinh_sq]
  ring

theorem strip_ne (hr : 0 < R) (hne : s ≠ t) : R*tanh s ≠ R*tanh t := by
  have hz : sinh (s-t) ≠ 0 :=
    fun h => sub_ne_zero.mpr hne (sinh_injective (h.trans sinh_zero.symm))
  rw [←sub_ne_zero,strip_sub]
  exact div_ne_zero (mul_ne_zero hr.ne' hz) (by positivity)

theorem tau_deriv (hr : 0 < R) (hne : s ≠ t) :
    HasDerivAt (fun u => gain R (R*tanh s) (R*tanh u)) (-1/sinh (t-s)) t := by
  have ht := cosh_pos t
  have hs := cosh_pos s
  have hh := kernel_deriv (strip_param hr s) (strip_param hr t) (strip_ne hr hne)
  convert hh.comp t (strip_deriv R t) using 1
  · rfl
  rw [strip_radius hr,strip_radius hr,←neg_sub (R*tanh t),strip_sub]
  field_simp

end Mimics.Endpoint
