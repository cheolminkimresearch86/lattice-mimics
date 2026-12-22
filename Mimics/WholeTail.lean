module

public import Mimics.TailCell

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem shifted_tail (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (hj : 1 ≤ j) (hd : j ≤ Cuts.len n) (K : ℕ) (side : Bool) :
    |(∫ u in gridline K j..gridline K (Cuts.len n), weightedFn (inward n K side w) u)
      - Cuts.weighted (Cuts.len n) j (Cuts.face (Cuts.len n) side w)| ≤ A*((K:ℝ)+1) := by
  have hu : ∀ i ∈ Set.Ico j (Cuts.len n), IntervalIntegrable
      (weightedFn (inward n K side w)) volume (gridline K i) (gridline K (i+1)) := by
    intro i hi
    have hp := hj.trans hi.1
    exact weight_interval (interval_inward ha hw K side _ _) (zero_lt_one.trans_le (grid_pos hp K))
      (zero_lt_one.trans_le (grid_pos (by omega : 1 ≤ i+1) K))
  rw [←intervalIntegral.sum_integral_adjacent_intervals_Ico hd hu,Cuts.weighted,
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i hi => tail_cell ha hw
    (hj.trans (Finset.mem_Ico.mp hi).1) (Finset.mem_Ico.mp hi).2 K side)).trans
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa using shift_sum hj hd (K+1)) ha

theorem tail_index (ht : 1 ≤ t) (hu : t ≤ 2*radius n K) :
    1 ≤ min (Cuts.len n) ⌈t⌉₊ ∧
      |gridline K (min (Cuts.len n) ⌈t⌉₊)-t| ≤ (K:ℝ)+1 := by
  have hs := Nat.le_ceil t
  have hh : 1 ≤ ⌈t⌉₊ := by exact_mod_cast ht.trans hs
  have hl : 1 ≤ Cuts.len n := by unfold Cuts.len;omega
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ t)
  rw [←grid_end] at hu
  refine ⟨le_min hl hh,abs_le.mpr ?_⟩
  unfold gridline at *
  have h1 : ((min (Cuts.len n) ⌈t⌉₊:ℕ):ℝ) ≤ ⌈t⌉₊ := by exact_mod_cast min_le_right _ _
  constructor
  · rcases le_total (Cuts.len n) ⌈t⌉₊ with he|he
    · rw [min_eq_left he];linarith
    · rw [min_eq_right he];linarith
  · linarith

theorem end_guard_weight (n K : ℕ) (w : ℕ → ℝ) (side : Bool) :
    (∫ t in gridline K (Cuts.len n)..2*radius n K, weightedFn (inward n K side w) t) = 0 := by
  have hu : gridline K (Cuts.len n) ≤ 2*radius n K := by
    rw [←grid_end];exact le_add_of_nonneg_right (by positivity)
  apply (intervalIntegral.integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp)
  rw [Set.uIoc_of_le hu]
  filter_upwards [guard_zero n K side w,volume.ae_ne (2*radius n K)] with t ht hn hi
  rw [weightedFn,ht ⟨lt_of_le_of_lt (by unfold gridline;positivity) hi.1,hi.2.lt_of_ne hn⟩
    (Or.inr hi.1.le),zero_div]

theorem weighted_error (ha : 0 ≤ A) (hw : ∀ j < Cuts.len n, |w j| ≤ A)
    (ht : 1 ≤ t) (hu : t ≤ 2*radius n K) (side : Bool) :
    |(∫ u in t..2*radius n K, weightedFn (inward n K side w) u)
      - Cuts.weighted (Cuts.len n) (min (Cuts.len n) ⌈t⌉₊) (Cuts.face (Cuts.len n) side w)| ≤
        2*A*((K:ℝ)+1) := by
  obtain ⟨hj,hd⟩ := tail_index ht hu
  have hp := grid_pos hj K
  have hq := grid_pos (by unfold Cuts.len;omega : 1 ≤ Cuts.len n) K
  have hr := zero_lt_one.trans_le (ht.trans hu)
  have hi := fun p q (hp : 1 ≤ p) (hq : 1 ≤ q) => weight_interval
    (interval_inward ha hw K side p q) (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi _ _ ht hp) (hi _ _ hp (ht.trans hu)),
    ←intervalIntegral.integral_add_adjacent_intervals (hi _ _ hp hq) (hi _ _ hq (ht.trans hu)),
    end_guard_weight,add_zero,add_sub_assoc]
  apply (abs_add_le _ _).trans
  have hh := (weight_easy ha (inward_bound ha hw K side) ht hp).trans
    (mul_le_mul_of_nonneg_left hd ha)
  linarith only [hh,shifted_tail ha hw hj (min_le_left _ _) K side]

end Mimics.Endpoint
