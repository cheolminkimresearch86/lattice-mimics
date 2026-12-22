module

public import Work2.Sine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 2: exact real Fourier coefficients of the proposed diffuse spectrum,
and consequences of the covariance formula for the reduced pair masses. -/

open MeasureTheory intervalIntegral
open scoped Interval

namespace Work2

/-- Integration by parts, evaluated through an explicit antiderivative. -/
theorem integral_x_cos_int_pi (j : ℤ) (hj : j ≠ 0) :
    (∫ x in (0:ℝ)..1, x * Real.cos (((j : ℝ) * Real.pi) * x)) =
      (Real.cos ((j : ℝ) * Real.pi) - 1) / (((j : ℝ) * Real.pi) ^ 2) := by
  let a : ℝ := j * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast hj) Real.pi_ne_zero
  let F : ℝ → ℝ := fun x => x * Real.sin (a * x) / a + Real.cos (a * x) / a ^ 2
  have hF (x : ℝ) : HasDerivAt F (x * Real.cos (a * x)) x := by
    have hl : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hs := (Real.hasDerivAt_sin (a * x)).comp x hl
    have hc := (Real.hasDerivAt_cos (a * x)).comp x hl
    convert (((hasDerivAt_id x).mul hs).div_const a).add (hc.div_const (a ^ 2)) using 1 <;>
      dsimp [F, Function.comp_def] <;> (try funext t) <;> (try simp only [Pi.add_apply]) <;> field_simp <;> ring
  calc
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by simp [F, a, Real.sin_int_mul_pi]; ring

/-- The unperturbed covariance coefficient at each integer lag. -/
noncomputable def referenceCov (j : ℤ) : ℝ :=
  (if j = 0 then 1 / 2 else 0) - (halfSine j) ^ 2 / 4

theorem half_interval_diffuse_coefficient (j : ℤ) :
    (1/2 : ℝ) * (∫ x in (0:ℝ)..1, x * Real.cos (((j : ℝ) * Real.pi) * x)) =
      referenceCov j := by
  by_cases hj : j = 0
  · subst j
    norm_num [referenceCov, integral_id]
  have hn : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hp := Real.pi_ne_zero
  let a : ℝ := Real.pi * ((j : ℝ) / 2)
  have harg : (j : ℝ) * Real.pi = 2 * a := by dsimp [a]; ring
  have hd : Real.cos ((j : ℝ) * Real.pi) = 1 - 2 * (Real.sin a)^2 := by
    rw [harg, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq a]
  rw [integral_x_cos_int_pi j hj, hd]
  simp only [referenceCov, if_neg hj, halfSine,
    sineKernel_of_ne_zero (div_ne_zero hn (by norm_num : (2:ℝ) ≠ 0))]
  dsimp [a]
  field_simp
  ring

/-- The factor `1/4` is relative to Lebesgue measure on an interval of length two. -/
theorem diffuse_coefficient (j : ℤ) :
    (1/4 : ℝ) * (∫ x in (-1:ℝ)..1, |x| * Real.cos (((j : ℝ) * Real.pi) * x)) =
      referenceCov j := by
  let f : ℝ → ℝ := fun x => |x| * Real.cos (((j : ℝ) * Real.pi) * x)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hneg : (∫ x in (-1:ℝ)..0, f x) = ∫ x in (0:ℝ)..1, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1:ℝ)) f
    simpa [f, mul_neg] using h.symm
  have hpos : (∫ x in (0:ℝ)..1, f x) =
      ∫ x in (0:ℝ)..1, x * Real.cos (((j : ℝ) * Real.pi) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x := (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).1
    simp [f, abs_of_nonneg hx']
  change (1/4 : ℝ) * (∫ x in (-1:ℝ)..1, f x) = _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), hneg, hpos, ← half_interval_diffuse_coefficient j]
  ring

/-- Coefficientwise closure of the pair formula, including the diagonal. -/
theorem raw_pair_mass_of_cov (r mass : ℤ → ℝ)
    (hraw : ∀ j, mass j = 2 * (r j + 1 / 4))
    (hcov : ∀ j, r j = referenceCov j) (j : ℤ) :
    mass j = (if j = 0 then 1 else 0) + (1 - (halfSine j)^2) / 2 := by
  rw [hraw, hcov, referenceCov]
  split_ifs <;> ring

theorem collision_upper_of_first_lag (c r₁ : ℝ)
    (hcov : r₁ = referenceCov 1 - c / 2) (hraw : 0 ≤ 2 * (r₁ + 1 / 4)) :
    c ≤ 1 / 2 - 2 / Real.pi ^ 2 := by
  have hs : halfSine 1 = 2 / Real.pi := by
    rw [halfSine]; norm_num [sineKernel_of_ne_zero, ← div_mul_eq_mul_div]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  have hπ := Real.pi_ne_zero
  norm_num [referenceCov, hs] at hcov
  rw [div_pow] at hcov
  simp only [div_eq_mul_inv] at hcov ⊢
  linarith

#print axioms integral_x_cos_int_pi
#print axioms half_interval_diffuse_coefficient
#print axioms diffuse_coefficient
#print axioms raw_pair_mass_of_cov
#print axioms collision_upper_of_first_lag

end Work2
