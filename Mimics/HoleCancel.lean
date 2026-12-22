module

public import Mimics.HoleFactors

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Finset Matrix Filter Topology
open scoped ComplexConjugate Matrix InnerProductSpace
namespace Mimics.Hole

/- A translation difference can have an ordinary integral even when its
primitive is only square integrable. Trim the primitive near zero. -/

def trim (a x : ℝ) := x - max (-a) (min a x)

theorem trim_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖trim a x‖ ≤ a⁻¹ * x^2 := by
  rw [Real.norm_eq_abs,trim,← div_eq_inv_mul,le_div_iff₀ ha]
  rcases le_total x (-a) with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith
  rw [max_eq_right (le_min (by linarith) h)]
  rcases le_total x a with h'|h'
  · rw [min_eq_right h',sub_self,abs_zero,zero_mul];positivity
  · rw [min_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]
    nlinarith

theorem trim_diff (a x y : ℝ) : ‖trim a x - trim a y‖ ≤ 2 * ‖x-y‖ := by
  unfold trim
  rw [sub_sub_sub_comm,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simp only [Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

theorem cancel {F : ℝ → ℝ} (s : ℝ) (hc : Continuous F)
    (hi : Integrable (fun x => F x ^ 2))
    (hd : Integrable (fun x => F (x-s) - F x)) :
    (∫ x, F (x-s) - F x) = 0 := by
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  let f (n : ℕ) (x : ℝ) := trim (a n) (F x)
  have hf (n) : Integrable (f n) := by
    refine (hi.const_mul (a n)⁻¹).mono' (by unfold f trim;fun_prop) (ae_of_all _ fun x =>
      trim_le (by unfold a;positivity) _)
  have ht (x) : Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    have ht' : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h : Continuous (fun t => trim t (F x)) := by unfold trim; fun_prop
    simpa only [f,Function.comp_def,trim,neg_zero,max_eq_left (min_le_left (0:ℝ) (F x)),sub_zero] using
      (h.tendsto 0).comp ht'
  have H := tendsto_integral_of_dominated_convergence
    (F := fun n x => f n (x-s) - f n x) (fun x => 2 * ‖F (x-s) - F x‖)
    (fun n => ((hf n).comp_sub_right s |>.sub (hf n)).aestronglyMeasurable)
    (hd.norm.const_mul 2) (fun n => ae_of_all _ fun x => trim_diff _ _ _)
    (ae_of_all _ fun x => (ht (x-s)).sub (ht x))
  apply tendsto_nhds_unique H
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [integral_sub ((hf n).comp_sub_right s) (hf n),integral_sub_right_eq_self,sub_self]


end Mimics.Hole
