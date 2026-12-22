module

public import Mathlib.Analysis.PSeries
public import Work2.ModulatedPoisson
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! Integrate the dual Poisson identity against a finite spectral measure. -/

open Set MeasureTheory Filter SchwartzMap
open scoped FourierTransform
namespace Work2

noncomputable def modulation (t x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t*x:ℝ):ℂ)*Complex.I)

@[simp] theorem norm_modulation (t x : ℝ) : ‖modulation t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem summable_half_samples (f : SchwartzMap ℝ ℂ) : Summable (fun i : ℤ => f ((i:ℝ)/2)) := by
  have h := summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
    (((dilateHalf f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  simpa [Function.comp_def, dilateHalf_apply] using h

/-- A bounded frequency mixture of exponentials may multiply a strict pair test.
Absolute summability, integrability and both interchanges are proved here. -/
theorem poisson_half_mixture {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (t : A → ℝ) (hm : Measurable t) (ht : ∀ᵐ a ∂ν, |t a| ≤ 1)
    (f : SchwartzMap ℝ ℂ) (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) :
    (∑' i : ℤ, f ((i:ℝ)/2) * ∫ a, modulation (t a) ((i:ℝ)/2) ∂ν) =
      2 * ∫ x, f x * ∫ a, modulation (t a) x ∂ν := by
  let G (a : A) (x : ℝ) : ℂ := f x * modulation (t a) x
  have hmeas : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G modulation
    fun_prop
  have hnorm (a : A) (x : ℝ) : ‖G a x‖ = ‖f x‖ := by simp [G]
  have hint (x : ℝ) : Integrable (fun a => G a x) ν := by
    apply (integrable_const ‖f x‖).mono' (hmeas.comp measurable_prodMk_right).aestronglyMeasurable
    exact ae_of_all _ fun a => (hnorm a x).le
  have hprod : Integrable (Function.uncurry G) (ν.prod volume) := by
    apply ((integrable_const (1:ℝ) (μ := ν)).mul_prod f.integrable.norm).mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa [Function.uncurry] using (hnorm z.1 z.2).le
  have hts : Summable (fun i : ℤ => ∫ a, ‖G a ((i:ℝ)/2)‖ ∂ν) := by
    simp_rw [hnorm, integral_const, smul_eq_mul]
    exact (summable_half_samples f).norm.mul_left _
  calc
    _ = ∑' i : ℤ, ∫ a, G a ((i:ℝ)/2) ∂ν := by simp [G, integral_const_mul]
    _ = ∫ a, ∑' i : ℤ, G a ((i:ℝ)/2) ∂ν :=
      integral_tsum_of_summable_integral_norm (fun i => hint _) hts
    _ = ∫ a, (2 * ∫ x, G a x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ht] with a ha
      exact poisson_half_wave f hf _ ha
    _ = 2 * ∫ x, ∫ a, G a x ∂ν := by rw [integral_const_mul, integral_integral_swap hprod]
    _ = _ := by simp [G, integral_const_mul]

#print axioms summable_half_samples
#print axioms poisson_half_mixture
end Work2
