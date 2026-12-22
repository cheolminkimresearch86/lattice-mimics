module

public import Mimics.BinaryHoeffding
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace Mimics.Bounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem chord {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (u : ℝ) :
    exp (u*x) ≤ (b-x)/(b-a)*exp (u*a) + (x-a)/(b-a)*exp (u*b) := by
  have hd := sub_pos.mpr hab
  have hp := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hq := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have he : (b-x)/(b-a)+(x-a)/(b-a) = 1 := by field_simp; ring
  have ht := convexOn_exp.2 (mem_univ (u*a)) (mem_univ (u*b)) hp hq he
  simp only [smul_eq_mul] at ht
  rw [show (b-x)/(b-a)*(u*a)+(x-a)/(b-a)*(u*b) = u*x by field_simp;ring] at ht
  exact ht

theorem endpoint_mgf {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (u : ℝ) :
    (b-x)/(b-a)*exp (u*a) + (x-a)/(b-a)*exp (u*b) ≤
    exp (u*x + u^2*((b-a)/2)^2/2) := by
  have hd := sub_pos.mpr hab
  rcases hx.1.eq_or_lt with rfl|h1
  · rw [div_self hd.ne',one_mul,sub_self,zero_div,zero_mul,add_zero]
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  rcases hx.2.eq_or_lt with rfl|h2
  · rw [div_self hd.ne',one_mul,sub_self,zero_div,zero_mul,zero_add]
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have h := Cover.binary_mgf (div_pos (sub_pos.mpr h2) hd) (div_pos (sub_pos.mpr h1) hd)
    (x := a) (y := b) (c := (b-a)/2) (by rw [abs_sub_comm,abs_of_pos hd];linarith) u
  rw [show (b-x)/(b-a)+(x-a)/(b-a) = 1 by field_simp;ring,div_one,one_mul,
    show (b-x)/(b-a)*a+(x-a)/(b-a)*b = x by field_simp;ring] at h
  exact h

variable {X : Ω → ℝ} {a b : ℝ}

theorem bounded_int (hm : AEMeasurable X μ) (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) :
    Integrable X μ := by
  apply (integrable_const (max |a| |b|)).mono' hm.aestronglyMeasurable
  filter_upwards [hx] with x h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [h.1,neg_le_abs a,le_max_left |a| |b|],
    h.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩

theorem exp_int (hm : AEMeasurable X μ) (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) (u : ℝ) :
    Integrable (fun x => exp (u*X x)) μ := by
  have h : AEMeasurable (fun x => exp (u*X x)) μ := by fun_prop
  apply (integrable_const (exp (max (u*a) (u*b)))).mono' h.aestronglyMeasurable
  filter_upwards [hx] with x ht
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  rcases le_total 0 u with hu|hu
  · exact (mul_le_mul_of_nonneg_left ht.2 hu).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left ht.1 hu).trans (le_max_left _ _)

end Mimics.Bounds
