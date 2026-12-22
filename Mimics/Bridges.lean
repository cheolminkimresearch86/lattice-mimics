module

public import Mimics.Targets
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! Selected manuscript bridges for §§1, 3, 5 and 9. -/
noncomputable section
open MeasureTheory Set Work2.Model
namespace Mimics

theorem read_law {a : ℝ} (ha : 0 < a) {J : Measure Joint} (hj : JointLaw J) :
    (physical ha J).map (readCounts a) = J.map Prod.snd := by
  unfold physical
  rw [Measure.map_map (readCounts_measurable a) (grid_measurable ha)]
  apply Measure.map_congr
  filter_upwards [hj.2] with p hp
  exact read_grid ha hp p.2

theorem fixed_injective {a : ℝ} (ha : 0 < a) {θ : ℝ} (ht : θ ∈ Ico (0:ℝ) 1) :
    Function.Injective (fixed ha θ) := by
  have hm : Measurable (grid ha θ) :=
    (grid_measurable ha).comp (measurable_const.prodMk measurable_id)
  have hl (Q : Measure Counts) : (fixed ha θ Q).map (readCounts a) = Q := by
    unfold fixed
    rw [Measure.map_map (readCounts_measurable a) hm,
      show readCounts a ∘ grid ha θ = id from funext (read_grid ha ht), Measure.map_id]
  intro P Q he
  exact (hl P).symm.trans ((congrArg (Measure.map (readCounts a)) he).trans (hl Q))

/-- A geometric fact on the sum-zero trace, not an assertion of
support inclusion for full tests away from that hyperplane. -/
theorem trace_bound {r : ℕ} (x : Coordinates r) (hz : ∑ i, x i = 0) (i : Fin r) :
    2 * |x i| ≤ ∑ j, |x j| := by
  have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
  rw [hz] at h
  have hs : (∑ j ∈ Finset.univ.erase i, x j) = -x i := by linarith
  have ht := Finset.abs_sum_le_sum_abs x (Finset.univ.erase i)
  rw [hs, abs_neg] at ht
  rw [← Finset.add_sum_erase Finset.univ (fun j => |x j|) (Finset.mem_univ i)]
  linarith

theorem old_trace_to_box {r : ℕ} (x : Coordinates r) (hz : ∑ i, x i = 0)
    (ht : ∑ j, |x j| < 2) : ∀ i, |x i| < 1 := by
  intro i
  linarith [trace_bound x hz i]

theorem box_to_old_trace_three (x : Coordinates 3) (hz : ∑ i, x i = 0)
    (hb : ∀ i, |x i| < 1) : ∑ j, |x j| < 2 := by
  have h0 := abs_lt.mp (hb 0)
  have h1 := abs_lt.mp (hb 1)
  have h2 := abs_lt.mp (hb 2)
  simp only [Fin.sum_univ_three] at hz ⊢
  rcases le_total 0 (x 0) with h|h <;> (first | rw [abs_of_nonneg h] | rw [abs_of_nonpos h]) <;>
    rcases le_total 0 (x 1) with u|u <;> (first | rw [abs_of_nonneg u] | rw [abs_of_nonpos u]) <;>
    rcases le_total 0 (x 2) with v|v <;> (first | rw [abs_of_nonneg v] | rw [abs_of_nonpos v]) <;> linarith

theorem box_to_old_trace_small {r : ℕ} (hr : r ≤ 3) (x : Coordinates r)
    (hz : ∑ i, x i = 0) (hb : ∀ i, |x i| < 1) : ∑ j, |x j| < 2 := by
  have hv : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · simp
  · simpa using (lt_trans (hb 0) (by norm_num : (1:ℝ)<2))
  · rw [Fin.sum_univ_two]
    linarith [hb 0, hb 1]
  · exact box_to_old_trace_three x hz hb

theorem fourth_order_witness :
    ∃ x : Coordinates 4, (∑ i, x i) = 0 ∧ (∀ i, |x i| < 1) ∧ 2 < ∑ i, |x i| := by
  refine ⟨fun i => if i.val < 2 then 3/5 else -(3/5), ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ]
  · intro i; dsimp only; split <;> norm_num
  · norm_num [Fin.sum_univ_succ]

/-- The strict existence inequality in B follows from the last lower
bound in Lemma 2.1. No use of the existence theorem. -/
theorem below_implies_interior {P : Measure Counts} {a B : ℝ}
    (hr : 2*a-1 < rho P) (h : a*B < threshold P) : a*(1+B) < 1 := by
  unfold threshold at h
  linarith

end Mimics
