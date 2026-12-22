module

public import Mimics.KernelDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def greenPrimitive (R x y : ℝ) := (y-x)*gain R x y + √(R^2-x^2) * arcsin (y/R)

theorem continuous_gain_product (hx : |x| < R) :
    Continuous (fun y => (y-x)*gain R x y) := by
  have hr := (abs_nonneg x).trans_lt hx
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y = x
  · subst y
    rw [continuousAt_iff_punctured_nhds]
    have ht := ((continuous_id'.sub (continuous_const (y:=x))).tendsto x).mono_left
      (nhdsWithin_le_nhds (s:={x}ᶜ))
    have hlog := (Real.continuous_mul_log.tendsto _).comp ht
    have hs := (ht.mul (singularity hx)).sub hlog
    simp only [Pi.sub_apply,sub_self,zero_mul,Function.comp_def] at hs ⊢
    apply hs.congr'
    filter_upwards with z
    rw [abs_sub_comm,log_abs]
    ring
  · apply ContinuousAt.mul (by fun_prop)
    apply continuous_arsinh.continuousAt.comp
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero hr.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h)))

theorem green_continuous (hx : |x| < R) : Continuous (greenPrimitive R x) :=
  (continuous_gain_product hx).add (continuous_const.mul
    (continuous_arcsin.comp (continuous_id'.div_const _)))

theorem asin_deriv (hy : |y| < R) :
    HasDerivAt (fun y => arcsin (y/R)) (1/√(R^2-y^2)) y := by
  have hr := (abs_nonneg y).trans_lt hy
  have ha : |y/R| < 1 := by rw [abs_div,abs_of_pos hr,div_lt_one hr];exact hy
  have hd := hasDerivAt_arcsin (abs_lt.mp ha).1.ne' (abs_lt.mp ha).2.ne
  convert hd.comp y ((hasDerivAt_id' y).div_const R) using 1
  · rfl
  rw [show 1-(y/R)^2 = (R^2-y^2)/R^2 by field_simp,
    sqrt_div (disk_pos hy).le,sqrt_sq hr.le]
  field_simp

theorem green_deriv (hx : |x| < R) (hy : |y| < R) (hne : x ≠ y) :
    HasDerivAt (greenPrimitive R x) (gain R x y) y := by
  have hu := (kernel_deriv hx hy hne).deriv
  have ht := kernel_deriv_id hx hy hne
  rw [hu] at ht
  convert (((hasDerivAt_id' y).sub_const x).mul (kernel_deriv hx hy hne)).add
    ((asin_deriv hy).const_mul (√(R^2-x^2))) using 1
  · rfl
  rw [ht]
  ring

end Mimics.Endpoint
