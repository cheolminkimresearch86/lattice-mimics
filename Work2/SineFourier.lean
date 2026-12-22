module

public import Work2.Sine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Fourier normalization and pointwise domination for the three-point test
in Section 3. The interval integral uses the positive sign of Fourier inversion. -/

open Filter
open scoped Interval Topology
namespace Work2

theorem sineKernel_eq_intervalIntegral (x : ℝ) :
    (sineKernel x : ℂ) = ∫ t : ℝ in (-(1/2))..(1/2),
      Complex.exp ((2 * ((Real.pi * x : ℝ) : ℂ) * Complex.I) * t) := by
  by_cases hx : x = 0
  · subst x
    norm_num [intervalIntegral.integral_const]
  set u : ℂ := ((Real.pi * x : ℝ) : ℂ)
  have hu : u ≠ 0 := by
    change ((Real.pi * x : ℝ) : ℂ) ≠ 0
    exact_mod_cast mul_ne_zero Real.pi_ne_zero hx
  have hc : (2 * u * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hu) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, sineKernel_of_ne_zero hx, Complex.ofReal_div,
    Complex.ofReal_sin]
  change Complex.sin u / u = _
  have hp : (2 * u * Complex.I) * (((1/2 : ℝ)) : ℂ) = u * Complex.I := by
    push_cast
    ring
  have hn : (2 * u * Complex.I) * ((-(1/2 : ℝ)) : ℂ) = (-u) * Complex.I := by
    push_cast
    ring
  rw [hp, Complex.ofReal_neg, hn, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  field_simp [hu, Complex.I_ne_zero]
  ring

theorem abs_sineKernel_le_one (x : ℝ) : |sineKernel x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h : 0 < |Real.pi * x| := abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hx)
  rw [sineKernel_of_ne_zero hx, abs_div, div_le_iff₀ h, one_mul]
  exact Real.abs_sin_le_abs

theorem abs_sineKernel_mul_argument_le (x : ℝ) : |sineKernel x| * |Real.pi * x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sineKernel_of_ne_zero hx, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr
    (mul_ne_zero Real.pi_ne_zero hx))]
  exact Real.abs_sin_le_one _

/-- A common bound for every contracted factor in the approximation r → 1. -/
theorem abs_sineKernel_scaled_le (r x : ℝ) (hr : 1/2 ≤ r) :
    |sineKernel (r*x)| ≤ 2 / (1 + |x|) := by
  have hr0 : 0 ≤ r := by linarith
  have h₀ : 0 ≤ |sineKernel (r*x)| := abs_nonneg _
  have h₁ := abs_sineKernel_le_one (r*x)
  have h₂ := abs_sineKernel_mul_argument_le (r*x)
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hr0] at h₂
  have hπr : 1 ≤ Real.pi * r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) hr0]
  have h₃ := mul_le_mul_of_nonneg_right hπr (mul_nonneg h₀ (abs_nonneg x))
  apply (le_div_iff₀ (by positivity : 0 < 1 + |x|)).mpr
  nlinarith

/-- Vanishing of cross-block entries when the two anchors separate. -/
theorem tendsto_sineKernel_of_abs_atTop {α : Type*} {l : Filter α} {v : α → ℝ}
    (hv : Tendsto (fun t => |v t|) l atTop) :
    Tendsto (fun t => sineKernel (v t)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun t => 2 / (1 + |v t|)) (fun _ => norm_nonneg _) (fun t => ?_) ?_
  · simpa using abs_sineKernel_scaled_le 1 (v t) (by norm_num)
  · have htop : Tendsto (fun t => 1 + |v t|) l atTop :=
      tendsto_atTop_mono (fun t => show |v t| ≤ 1 + |v t| by linarith) hv
    simpa [div_eq_mul_inv] using htop.inv_tendsto_atTop.const_mul (2:ℝ)

#print axioms Work2.tendsto_sineKernel_of_abs_atTop
#print axioms Work2.sineKernel_eq_intervalIntegral
#print axioms Work2.abs_sineKernel_le_one
#print axioms Work2.abs_sineKernel_mul_argument_le
#print axioms Work2.abs_sineKernel_scaled_le

end Work2
