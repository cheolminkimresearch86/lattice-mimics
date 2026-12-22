module

public import Work2.W8CutoffFourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! The explicit quartic probability density of Appendix A, its rescaling and
uniform bound. -/
open MeasureTheory Set
open scoped Interval
namespace Work2.Cutoffs

noncomputable def quartic (x : ℝ) : ℝ := 15/16*(1-x^2)^2
noncomputable def polynomialDensity : ℝ → ℝ := (Icc (-1) 1).indicator quartic

theorem quartic_mass : (∫ x in (-1:ℝ)..1, quartic x) = 1 := by
  let A (x : ℝ) := 15/16*(x-2*x^3/3+x^5/5)
  have hA (x : ℝ) : HasDerivAt A (quartic x) x := by
    dsimp only [A,quartic]
    convert (HasDerivAt.const_mul (15/16:ℝ)
      (((hasDerivAt_id x).sub ((((hasDerivAt_id x).pow 3).const_mul 2).div_const 3)).add
        (((hasDerivAt_id x).pow 5).div_const 5))) using 1 <;> simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hA x)
    ((by unfold quartic; fun_prop : Continuous quartic).intervalIntegrable _ _)]
  norm_num [A]

theorem polynomial_integrable : Integrable polynomialDensity :=
  (integrable_indicator_iff measurableSet_Icc).2
    ((by unfold quartic; fun_prop : Continuous quartic).continuousOn.integrableOn_compact isCompact_Icc)

theorem polynomial_mass : ∫ x, polynomialDensity x = 1 := by
  rw [polynomialDensity,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact quartic_mass

theorem polynomial_nonneg (x : ℝ) : 0 ≤ polynomialDensity x := by
  by_cases h : x ∈ Icc (-1:ℝ) 1
  · rw [polynomialDensity,indicator_of_mem h]; unfold quartic; positivity
  · rw [polynomialDensity,indicator_of_notMem h]

theorem polynomial_le_one (x : ℝ) : polynomialDensity x ≤ 1 := by
  by_cases h : x ∈ Icc (-1:ℝ) 1
  · rw [polynomialDensity,indicator_of_mem h]; unfold quartic
    have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
    nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0 ≤ 2-x^2 by linarith)]
  · rw [polynomialDensity,indicator_of_notMem h]; norm_num

theorem polynomial_even (x : ℝ) : polynomialDensity (-x) = polynomialDensity x := by
  have iff' : -x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (-1:ℝ) 1 := by
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases h : x ∈ Icc (-1:ℝ) 1
  · simp only [polynomialDensity,indicator_of_mem (iff'.2 h),indicator_of_mem h]; simp [quartic]
  · simp only [polynomialDensity,indicator_of_notMem (mt iff'.1 h),indicator_of_notMem h]

noncomputable def polynomialKernel (γ : ℝ) (hγ : 0 < γ) : Kernel γ where
  density := fun x => γ⁻¹ * polynomialDensity (x/γ)
  integrable := (polynomial_integrable.comp_div hγ.ne').const_mul _
  nonneg := fun x => mul_nonneg (inv_nonneg.mpr hγ.le) (polynomial_nonneg _)
  even := fun x => by rw [neg_div,polynomial_even]
  support := by
    intro x hx
    by_contra h
    have hc : x/γ ∉ Icc (-1) 1 := by
      rintro ⟨hl,hr⟩
      exact h ⟨by linarith [(le_div_iff₀ hγ).1 hl], by linarith [(div_le_iff₀ hγ).1 hr]⟩
    exact hx (by simp only [polynomialDensity,indicator_of_notMem hc,mul_zero])
  mass := by
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hγ,polynomial_mass,smul_eq_mul,
      mul_one,inv_mul_cancel₀ hγ.ne']

theorem polynomialKernel_sup {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    (polynomialKernel γ hγ).density x ≤ 1/γ := by
  simpa only [polynomialKernel,one_div,mul_one] using
    mul_le_mul_of_nonneg_left (polynomial_le_one (x/γ)) (inv_nonneg.mpr hγ.le)

theorem inverse_polynomialKernel {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    inverse (polynomialKernel γ hγ).density x = inverse polynomialDensity (γ*x) := by
  let H (t : ℝ) := modulation t (γ*x) * (polynomialDensity t : ℂ)
  have he (t : ℝ) :
      modulation t x * ((polynomialKernel γ hγ).density t:ℂ) = (γ⁻¹:ℝ) • H (t/γ) := by
    have hm : modulation (t/γ) (γ*x) = modulation t x := by
      unfold modulation
      have hh : 2*Real.pi*(t/γ)*(γ*x) = 2*Real.pi*t*x := by field_simp <;> ring
      rw [hh]
    dsimp only [H,polynomialKernel]
    rw [hm,Complex.real_smul]
    push_cast; ring
  simp only [inverse,he,integral_smul,Measure.integral_comp_div,abs_of_pos hγ,
    smul_smul,inv_mul_cancel₀ hγ.ne',one_smul]
  rfl

theorem norm_inverse_kernel_le_one {γ : ℝ} (K : Kernel γ) (x : ℝ) :
    ‖inverse K.density x‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul,norm_modulation,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (K.nonneg _),K.mass] using (le_rfl : (1:ℝ) ≤ 1)

#print axioms polynomialKernel
#print axioms polynomialKernel_sup
#print axioms inverse_polynomialKernel
end Work2.Cutoffs
