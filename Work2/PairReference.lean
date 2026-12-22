module

public import Work2.PairQuadrature
public import Work2.TripleLimit

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! The reference pair weights satisfy the strict pair tests. This proof
uses the two frequency-box variables of the sinc square and modulated Poisson. -/

open Set MeasureTheory Filter SchwartzMap
namespace Work2

noncomputable abbrev bandMeasure : Measure ℝ :=
  volume.restrict (Ioc (-(1/2):ℝ) (1/2))

theorem box_modulation (x : ℝ) :
    (∫ t, modulation t x ∂bandMeasure) = (sineKernel x : ℂ) := by
  rw [sineKernel_eq_intervalIntegral, intervalIntegral.integral_of_le (by norm_num)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  unfold modulation
  apply congrArg Complex.exp
  push_cast; ring

private theorem box_square (x : ℝ) :
    (∫ z : ℝ × ℝ, modulation (z.1+z.2) x ∂bandMeasure.prod bandMeasure) = (sineKernel x : ℂ)^2 := by
  have hw (z : ℝ × ℝ) : modulation (z.1+z.2) x = modulation z.1 x * modulation z.2 x := by
    unfold modulation
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hw]
  rw [integral_prod_mul (fun t => modulation t x) (fun t => modulation t x), box_modulation, sq]

theorem half_grid_sine_square (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) :
    (∑' k : ℤ, f ((k:ℝ)/2) * (halfSine k : ℂ)^2) =
      2 * ∫ x, f x * (sineKernel x : ℂ)^2 := by
  have hbox : ∀ᵐ z : ℝ × ℝ ∂bandMeasure.prod bandMeasure, |z.1+z.2| ≤ 1 := by
    have measurableBand : MeasurableSet {z : ℝ × ℝ | |z.1 + z.2| ≤ 1} :=
      (isClosed_le (f := fun z : ℝ × ℝ => |z.1+z.2|) (by fun_prop) continuous_const).measurableSet
    apply (Measure.ae_prod_iff_ae_ae measurableBand).mpr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -(1/2:ℝ)) (b := 1/2))] with a ha
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -(1/2:ℝ)) (b := 1/2))] with b hb
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := poisson_half_mixture (bandMeasure.prod bandMeasure) (fun z : ℝ × ℝ => z.1+z.2)
    (by fun_prop) hbox f hf
  simp only [box_square] at h
  exact h

theorem half_grid_pair_reference (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) :
    (∑' k : ℤ, f ((k:ℝ)/2) * (1-(halfSine k : ℂ)^2)) =
      2 * ∫ x, f x * (1-(sineKernel x : ℂ)^2) := by
  have hb (x : ℝ) : ‖(sineKernel x : ℂ)^2‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one x)
  have hs : Summable (fun k : ℤ => f ((k:ℝ)/2) * (halfSine k : ℂ)^2) := by
    apply Summable.of_norm_bounded (summable_half_samples f).norm
    intro k
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hi : Integrable (fun x : ℝ => f x * (sineKernel x : ℂ)^2) := by
    apply f.integrable.norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    apply ae_of_all
    intro x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hconst := poisson_half_wave f hf 0 (by norm_num)
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hconst
  simp_rw [mul_sub, mul_one]
  rw [(summable_half_samples f).tsum_sub hs, hconst, half_grid_sine_square f hf,
    integral_sub f.integrable hi, mul_sub]

#print axioms box_modulation
#print axioms half_grid_sine_square
#print axioms half_grid_pair_reference
end Work2
