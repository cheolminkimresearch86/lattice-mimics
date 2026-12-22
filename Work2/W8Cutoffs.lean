module

public import Work2.SineBandDefinition
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The interval convolutions shared by Section 5 and Appendix A.
Endpoint choices for the frequency intervals are immaterial for Lebesgue integration. -/
open MeasureTheory Set
open scoped Convolution ContDiff
namespace Work2.Cutoffs

/-- A probability density of width γ; smoothness is imposed only when required. -/
structure Kernel (γ : ℝ) where
  density : ℝ → ℝ
  integrable : Integrable density
  nonneg : ∀ x, 0 ≤ density x
  even : ∀ x, density (-x) = density x
  support : Function.support density ⊆ Icc (-γ) γ
  mass : ∫ x, density x = 1

noncomputable def window {γ : ℝ} (K : Kernel γ) (r : ℝ) : ℝ → ℝ := box r ⋆ K.density
noncomputable def edge {γ : ℝ} (K : Kernel γ) := window K (1/2)
noncomputable def inner {γ : ℝ} (K : Kernel γ) := window K (1/2-2*γ)
noncomputable def difference {γ : ℝ} (K : Kernel γ) (x : ℝ) := edge K x - inner K x

theorem box_integrable (r : ℝ) : Integrable (box r) := by
  unfold box
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const measure_Icc_lt_top.ne


theorem box_nonneg (r x : ℝ) : 0 ≤ box r x := by
  by_cases h : x ∈ Icc (-r) r <;> simp [box,h]

theorem box_le_one (r x : ℝ) : box r x ≤ 1 := by
  by_cases h : x ∈ Icc (-r) r <;> simp [box,h]

theorem box_integral (r : ℝ) (hr : 0 ≤ r) : (∫ x, box r x) = 2*r := by
  simp only [box, integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

variable {γ : ℝ} (K : Kernel γ)
theorem window_integrable (r : ℝ) : Integrable (window K r) :=
  (box_integrable r).integrable_convolution _ K.integrable

theorem window_apply (r x : ℝ) : window K r x = ∫ y, box r (x-y) * K.density y := by
  exact convolution_eq_swap _

private theorem integrand_integrable (r x : ℝ) :
    Integrable (fun y => box r (x-y) * K.density y) := by
  let A : Set ℝ := (fun y : ℝ => x-y) ⁻¹' Icc (-r) r
  have hA : MeasurableSet A := measurableSet_Icc.preimage (measurable_const.sub measurable_id)
  convert K.integrable.indicator hA using 1
  funext y
  by_cases h : x-y ∈ Icc (-r) r
  · rw [Set.indicator_of_mem (show y ∈ A from h)]
    simp [box,h]
  · rw [Set.indicator_of_notMem (show y ∉ A from h)]
    simp [box,h]

theorem window_integral (r : ℝ) (hr : 0 ≤ r) : (∫ x, window K r x) = 2*r := by
  rw [window, integral_convolution _ (box_integrable r) K.integrable, box_integral r hr, K.mass]
  simp

theorem window_nonneg (r x : ℝ) : 0 ≤ window K r x := by
  rw [window_apply]
  exact integral_nonneg fun y => mul_nonneg (box_nonneg _ _) (K.nonneg y)

theorem window_le_one (r x : ℝ) : window K r x ≤ 1 := by
  rw [window_apply, ← K.mass]
  exact integral_mono (integrand_integrable K r x) K.integrable fun y =>
    mul_le_of_le_one_left (K.nonneg y) (box_le_one _ _)

theorem window_mono {r s : ℝ} (h : r ≤ s) (x : ℝ) : window K r x ≤ window K s x := by
  rw [window_apply,window_apply]
  apply integral_mono (integrand_integrable K r x) (integrand_integrable K s x)
  intro y
  apply mul_le_mul_of_nonneg_right _ (K.nonneg y)
  by_cases h₁ : x-y ∈ Icc (-r) r
  · have h₂ : x-y ∈ Icc (-s) s := ⟨(neg_le_neg h).trans h₁.1,h₁.2.trans h⟩
    simp [box,h₁,h₂]
  · simpa [box,h₁] using box_nonneg s (x-y)

theorem window_support (r : ℝ) : tsupport (window K r) ⊆ Icc (-r-γ) (r+γ) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  rw [window_apply]
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro y
  by_cases hy : K.density y = 0
  · simp [hy]
  have hy' := K.support hy
  have hxy : x-y ∉ Icc (-r) r := by
    intro hxy; exact h ⟨by linarith [hy'.1,hxy.1], by linarith [hy'.2,hxy.2]⟩
  simp [box,hxy]

theorem window_plateau (r x : ℝ) (hx : |x| ≤ r-γ) : window K r x = 1 := by
  rw [window_apply, ← K.mass]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases hy : K.density y = 0
  · simp [hy]
  have hy' := K.support hy
  have hxy : x-y ∈ Icc (-r) r := ⟨by linarith [(abs_le.mp hx).1,hy'.2],
    by linarith [(abs_le.mp hx).2,hy'.1]⟩
  simp [box,hxy]

theorem inner_zero (hγ : γ < 1/8) : inner K 0 = 1 :=
  window_plateau K _ _ (by rw [abs_zero]; linarith)
theorem inner_support : tsupport (inner K) ⊆ Icc (-(1/2)+γ) (1/2-γ) := by
  unfold inner
  convert window_support K (1/2-2*γ) using 2 <;> ring
theorem difference_nonneg (hγ : 0 ≤ γ) (x : ℝ) : 0 ≤ difference K x :=
  sub_nonneg.mpr (window_mono K (by linarith : 1/2-2*γ ≤ 1/2) x)
theorem difference_integrable : Integrable (difference K) :=
  (window_integrable K _).sub (window_integrable K _)
theorem difference_integral (hγ : γ < 1/8) : (∫ x, difference K x) = 4*γ := by
  change (∫ x, edge K x - inner K x) = _
  rw [edge, inner, integral_sub (window_integrable K _) (window_integrable K _),
     window_integral K _ (by norm_num), window_integral K _ (by linarith)]
  ring
theorem difference_support (hγ₀ : 0 ≤ γ) (hγ : γ < 1/8) :
    tsupport (difference K) ⊆ Ioo (-1) 1 := by
  have he := window_support K (1/2)
  have hi := inner_support K
  have hs : tsupport (difference K) ⊆ tsupport (edge K) ∪ tsupport (inner K) := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra hn
    exact hx (by rw [difference,image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr h)),sub_self])
  apply hs.trans
  rintro x (hx|hx)
  · obtain ⟨h₁,h₂⟩ := he hx
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨h₁,h₂⟩ := hi hx
    exact ⟨by linarith,by linarith⟩

theorem difference_zero_near (hγ : 0 ≤ γ) {x : ℝ} (hx : |x| ≤ 1/2-3*γ) :
    difference K x = 0 := by
  rw [difference,edge, inner, window_plateau K _ _ (by linarith),window_plateau K _ _ (by linarith),sub_self]

theorem window_even (r x : ℝ) : window K r (-x) = window K r x := by
  simp only [window_apply]
  rw [← integral_neg_eq_self (fun y => box r (-x-y)*K.density y)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [K.even]
  have hh : -x - -y ∈ Icc (-r) r ↔ x-y ∈ Icc (-r) r := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases h : x-y ∈ Icc (-r) r
  · simp only [box,indicator_of_mem (hh.mpr h),indicator_of_mem h,Pi.one_apply]
  · simp only [box,indicator_of_notMem (mt hh.mp h),indicator_of_notMem h]

#print axioms window_integral
#print axioms inner_zero
#print axioms inner_support
#print axioms difference_support
#print axioms difference_integral
#print axioms difference_zero_near
end Work2.Cutoffs
