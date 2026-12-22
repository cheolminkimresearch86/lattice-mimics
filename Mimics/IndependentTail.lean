module

public import Mimics.Independent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace Mimics.Bounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open ProbabilityTheory Finset
variable {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} {a b : ι → ℝ}

omit [IsProbabilityMeasure μ] in
theorem one_tail {Y : Ω → ℝ} {v t u m : ℝ}
    (hv : 0 < v) (hs : t = 4*u/v ∨ t = -(4*u/v))
    (hi : Integrable (fun x => exp (t*Y x)) μ)
    (hb : (∫ x, exp (t*Y x) ∂μ) ≤ exp (t*m + t^2*v/8)) :
    μ.real {x | exp (t*m+4*u^2/v) ≤ exp (t*Y x)} ≤ exp (-2*u^2/v) := by
  have hr := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x => (exp_pos _).le) hi (exp (t*m+4*u^2/v))).trans hb
  apply (mul_le_mul_iff_right₀ (exp_pos (t*m+4*u^2/v))).mp
  rw [← exp_add]
  have he : t*m+t^2*v/8 = t*m+4*u^2/v+ -2*u^2/v := by
    rcases hs with rfl|rfl <;> field_simp <;> ring
  rwa [← he]

theorem independent_tail (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hx : ∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i))
    (hv : 0 < ∑ i,(b i-a i)^2) {u : ℝ} (hu : 0 < u) :
    μ.real {x | u < |(∑ i, X i x) - ∫ y, ∑ i, X i y ∂μ|} ≤
      2*exp (-2*u^2/(∑ i,(b i-a i)^2)) := by
  let v := ∑ i,(b i-a i)^2
  let t := 4*u/v
  let m := ∫ y, ∑ i, X i y ∂μ
  have ht : 0 < t := div_pos (by positivity) hv
  have hr : 4*u^2/v = t*u := by unfold t;ring
  have h1 := one_tail (u := u) hv (Or.inl rfl)
    (sum_exp_int hm hx t) (independent_mgf hi hm hx t)
  have h2 := one_tail (u := u) hv (Or.inr rfl)
    (sum_exp_int hm hx (-t)) (independent_mgf hi hm hx (-t))
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  intro x h
  simp only [Set.mem_ofPred_eq] at h ⊢
  rcases lt_abs.mp h with h|h
  · left
    simp only [Set.mem_ofPred_eq]
    apply exp_le_exp.mpr
    rw [hr]
    linarith [mul_lt_mul_of_pos_left h ht]
  · right
    simp only [Set.mem_ofPred_eq]
    apply exp_le_exp.mpr
    rw [hr]
    linarith [mul_lt_mul_of_pos_left h ht]

omit [IsProbabilityMeasure μ] in
theorem independent_zero (hx : ∀ i, ∀ᵐ x ∂μ, X i x ∈ Icc (a i) (b i))
    (hv : ∑ i,(b i-a i)^2 = 0) : ∀ᵐ x ∂μ, (∑ i, X i x) = ∑ i, a i := by
  filter_upwards [ae_all_iff.mpr hx] with x h
  apply sum_congr rfl
  intro i hi
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j-a j))).mp hv i hi
  have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  exact le_antisymm ((h i).2.trans_eq hz) (h i).1

end Mimics.Bounds
