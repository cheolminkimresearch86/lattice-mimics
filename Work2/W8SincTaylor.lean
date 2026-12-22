module

public import Work2.SineFourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! A global quadratic lower bound for the normalized sinc, used on small cells. -/
open MeasureTheory Set
open scoped Interval
namespace Work2.Cutoffs

theorem sinc_taylor_lower (x : ℝ) : 1-(Real.pi*x)^2/6 ≤ sineKernel x := by
  have hp (y : ℝ) (hy : 0<y) : 1-(Real.pi*y)^2/6 ≤ sineKernel y := by
    let z := Real.pi*y
    have hz : 0<z := mul_pos Real.pi_pos hy
    have h := intervalIntegral.integral_mono_on (μ := (volume:Measure ℝ)) hz.le
      ((by fun_prop : Continuous (fun t : ℝ => 1-t^2/2)).intervalIntegrable 0 z)
      (Real.continuous_cos.intervalIntegrable 0 z) (fun t _ => Real.one_sub_sq_div_two_le_cos)
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) ((by fun_prop : Continuous (fun t : ℝ => t^2/2)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_div,integral_pow,integral_cos] at h
    rw [sineKernel_of_ne_zero hy.ne', le_div_iff₀ hz]
    change (1-z^2/6)*z ≤ Real.sin z
    norm_num at h
    linarith
  rcases lt_trichotomy x 0 with h|rfl|h
  · have hh:=hp (-x) (neg_pos.mpr h);simpa using hh
  · norm_num
  · exact hp x h

#print axioms sinc_taylor_lower
end Work2.Cutoffs
