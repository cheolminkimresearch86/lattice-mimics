module

public import Work2.W8PolynomialKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Two integrations by parts for the polynomial kernel. The quartic and
its first derivative vanish at both endpoints, so no boundary measures occur. -/
open MeasureTheory Set
open scoped Interval
namespace Work2.Cutoffs

noncomputable def slope (s : ℝ) : ℂ := (2*Real.pi*s:ℝ)*Complex.I
private noncomputable def weighted (f : ℝ → ℝ) (s : ℝ) : ℂ :=
  ∫ t in (-1:ℝ)..1, (f t:ℂ)*modulation t s

theorem modulation_eq_exp (t s : ℝ) : modulation t s = Complex.exp (slope s * (t:ℂ)) := by
  unfold modulation slope
  congr 1; push_cast; ring

theorem norm_slope (s : ℝ) : ‖slope s‖ = 2*Real.pi*|s| := by
  simp [slope,norm_mul,abs_mul,abs_of_pos Real.pi_pos]

theorem modulation_derivative (s t : ℝ) :
    HasDerivAt (fun y => modulation y s) (slope s * modulation t s) t := by
  simp only [modulation_eq_exp]
  convert! (Complex.hasDerivAt_exp _).comp t (((hasDerivAt_id (t:ℂ)).const_mul (slope s)).comp_ofReal)
    using 1 <;> simp <;> ring

private theorem parts (f f' : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') (hl : f (-1) = 0) (hr : f 1 = 0) (s : ℝ) :
    slope s * weighted f s = -weighted f' s := by
  have hc' : Continuous (fun t => slope s * modulation t s) := by unfold modulation; fun_prop
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-1:ℝ)) (b := 1) (fun t _ => (hd t).ofReal_comp)
    (fun t _ => modulation_derivative s t)
    ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _) (hc'.intervalIntegrable _ _)
  simp only [hl,hr,Complex.ofReal_zero,zero_mul,sub_self,zero_sub] at H
  rw [weighted,← intervalIntegral.integral_const_mul]
  convert! H using 1
  apply intervalIntegral.integral_congr
  intro t ht
  ring

noncomputable def quarticD (x : ℝ) : ℝ := (15/4)*(x^3-x)
noncomputable def quarticDD (x : ℝ) : ℝ := (15/4)*(3*x^2-1)

theorem quartic_deriv (x : ℝ) : HasDerivAt quartic (quarticD x) x := by
  unfold quartic quarticD
  convert ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).pow 2).const_mul (15/16)) using 1 <;> simp <;> ring

theorem quarticD_deriv (x : ℝ) : HasDerivAt quarticD (quarticDD x) x := by
  unfold quarticD quarticDD
  convert ((((hasDerivAt_id x).pow 3).sub (hasDerivAt_id x)).const_mul (15/4)) using 1 <;> simp <;> ring

theorem quarticDD_bound {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : |quarticDD x| ≤ 15/2 := by
  have hs : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  unfold quarticDD
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg x],by nlinarith⟩

theorem polynomial_weak_second_L1 : (∫ t in Icc (-1:ℝ) 1, |quarticDD t|) ≤ 15 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := (volume:Measure ℝ))
    (f := fun t : ℝ => |quarticDD t|) (s := Icc (-1:ℝ) 1)
    measure_Icc_lt_top (C := 15/2) (fun x hx => by simpa using quarticDD_bound hx)
  have hp : 0 ≤ ∫ t in Icc (-1:ℝ) 1, |quarticDD t| := integral_nonneg (fun t => abs_nonneg _)
  norm_num [Real.norm_of_nonneg hp,measureReal_def,Real.volume_Icc] at h
  exact h

private theorem inverse_poly_weighted (s : ℝ) : inverse polynomialDensity s = weighted quartic s := by
  let B := Icc (-1:ℝ) 1
  have h (t : ℝ) : modulation t s * (polynomialDensity t:ℂ) = B.indicator (fun t => (quartic t:ℂ)*modulation t s) t := by
    by_cases ht : t ∈ B
    · simp only [polynomialDensity,indicator_of_mem (show t ∈ Icc (-1:ℝ) 1 from ht),indicator_of_mem ht,mul_comm]
    · simp only [polynomialDensity,indicator_of_notMem (show t ∉ Icc (-1:ℝ) 1 from ht),indicator_of_notMem ht,Complex.ofReal_zero,mul_zero]
  simp only [inverse,h]
  unfold weighted
  rw [integral_indicator (show MeasurableSet B from measurableSet_Icc),intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc

theorem polynomial_decay_product (s : ℝ) :
    ‖inverse polynomialDensity s‖*|s|^2 ≤ 1 := by
  have h₁ := parts quartic quarticD quartic_deriv (by unfold quarticD; fun_prop)
    (by norm_num [quartic]) (by norm_num [quartic]) s
  have h₂ := parts quarticD quarticDD quarticD_deriv (by unfold quarticDD; fun_prop)
    (by norm_num [quarticD]) (by norm_num [quarticD]) s
  have he : slope s * (slope s * inverse polynomialDensity s) = weighted quarticDD s := by
    rw [inverse_poly_weighted,h₁,mul_neg,h₂,neg_neg]
  have hbound : ‖weighted quarticDD s‖ ≤ 15 := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1)
      (f := fun t => (quarticDD t:ℂ)*modulation t s) (C := 15/2) (fun t ht => by
        rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
        simpa using quarticDD_bound (Ioc_subset_Icc_self ht))
    norm_num [weighted] at H ⊢
    exact H
  rw [← he,norm_mul,norm_mul,norm_slope] at hbound
  have hpi : 15 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hn := mul_le_mul_of_nonneg_right hpi (mul_nonneg (norm_nonneg (inverse polynomialDensity s)) (sq_nonneg |s|))
  nlinarith only [hn,hbound]

theorem polynomial_inverse_decay {s : ℝ} (hs : s ≠ 0) :
    ‖inverse polynomialDensity s‖ ≤ min 1 (|s|^2)⁻¹ := by
  apply le_min
  · apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul,norm_modulation,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (polynomial_nonneg _),polynomial_mass,le_rfl]
  · rw [← one_div,le_div_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hs))]
    exact polynomial_decay_product s

#print axioms polynomial_weak_second_L1
#print axioms polynomial_decay_product
#print axioms polynomial_inverse_decay
end Work2.Cutoffs
