module

public import Work2.W8PositiveSine
public import Work2.FactorialSummability
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

/-! Integral of the squared normalized sinc through the Fourier inversion
formula for the unit tent. This evaluates the integrated cross-block factor
in the quantitative determinant argument. -/
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Work2.W8

theorem integrable_sineKernel_sq : Integrable (fun x : ℝ => sineKernel x ^ 2) := by
  have h := (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num)).const_mul 4
  apply h.mono' (continuous_sineKernel.pow 2).aestronglyMeasurable
  filter_upwards with x
  have hv : |sineKernel x| ≤ 2/(1+|x|) := by simpa only [one_mul] using abs_sineKernel_scaled_le 1 x (by norm_num)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,
    Real.rpow_neg (by positivity),Real.rpow_two] 
  rw [sq_abs, div_pow] at hs
  convert hs using 1 <;> ring

theorem integral_sineKernel_sq : (∫ x : ℝ, sineKernel x ^ 2) = 1 := by
  let f (u : ℝ) : ℂ := overlap 1 u
  have hc : Continuous f := by unfold f overlap; fun_prop
  have hif : Integrable f := integrable_overlap_one.ofReal
  have htr (x : ℝ) : 𝓕⁻ f x = (sineKernel x : ℂ)^2 := by
    rw [←inverseWeight_eq_fourierInv (overlap 1)]
    exact sine_square_inverse_triangle x
  have hft (x : ℝ) : 𝓕 f x = ((sineKernel x)^2 : ℝ) := by
    have h := htr (-x)
    rwa [Real.fourierInv_eq_fourier_neg,neg_neg,sineKernel_neg,←Complex.ofReal_pow] at h
  have hi : Integrable (𝓕 f) := by simpa only [funext hft] using! integrable_sineKernel_sq.ofReal
  have he := congrFun (hc.fourier_fourierInv_eq hif hi) 0
  rw [show 𝓕⁻ f = (fun x : ℝ => (((sineKernel x)^2 : ℝ):ℂ)) from funext (fun x => (htr x).trans (Complex.ofReal_pow ..).symm)] at he
  rw [Real.fourier_real_eq_integral_exp_smul] at he
  simp only [mul_zero,Complex.ofReal_zero,zero_mul, Complex.exp_zero,one_smul,integral_complex_ofReal] at he
  have h0 : f 0 = 1 := by norm_num [f,overlap]
  rw [h0] at he
  exact_mod_cast he

#print axioms integrable_sineKernel_sq
#print axioms integral_sineKernel_sq
end Work2.W8
