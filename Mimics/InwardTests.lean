module

public import Mimics.Inward

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {D N r s : ℕ}
def ell (N : ℕ) (t : ℝ) := 1 + max 0 (log (N/t))
theorem ell_one (N : ℕ) (t : ℝ) : 1 ≤ ell N t := le_add_of_nonneg_right (le_max_left _ _)
theorem ell_pos (N : ℕ) (t : ℝ) : 0 < ell N t := zero_lt_one.trans_le (ell_one N t)
def invRoot (j : ℕ) := 1 / √(j:ℝ)
def tailW (s j : ℕ) := if s ≤ j then invRoot j else 0
def weighted (D s : ℕ) (e : ℕ → ℝ) := ∑ j ∈ Ico s D, e j / √(j:ℝ)
theorem invRoot_anti (hs : 0 < s) (hr : s ≤ r) : invRoot r ≤ invRoot s :=
  one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (by exact_mod_cast hr))
theorem trim {a : ℕ} (f : ℕ → ℝ) (h : ∀ j, D ≤ j → f j = 0) :
    ∑ j ∈ range D, box a (a+s) j * f j = mass f a s := by
  let I := Ico a (a+s)
  calc
    _ = ∑ j ∈ (range D ∩ I), f j := by
      rw [← filter_mem_eq_inter,sum_filter]
      simp [box,I,ite_mul]
    _ = _ := sum_subset inter_subset_right (by
      intro j hj hj'
      apply h
      by_contra! ht
      exact hj' (mem_inter.mpr ⟨mem_range.mpr ht,hj⟩))
theorem box_dot (D : ℕ) (b : Bool) (a s : ℕ) (e : ℕ → ℝ) :
    dot D (face D b (box a (a+s))) e = mass (face D b e) a s := by
  rw [face_dot]
  exact trim _ (fun j hj => by simp [face,not_lt.mpr hj])
theorem box_sq (D a s : ℕ) : energy D (box a (a+s)) ≤ s := by
  let I := Ico a (a+s)
  calc
    _ = ∑ _j ∈ (range D ∩ I), (1:ℝ) := by
      rw [← filter_mem_eq_inter,sum_filter]
      simp [box,I,energy,ite_pow]
    _ ≤ ∑ _j ∈ I, (1:ℝ) := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros;norm_num)
    _ = _ := by simp [I]
theorem tail_dot (D : ℕ) (b : Bool) (s : ℕ) (e : ℕ → ℝ) :
    dot D (face D b (tailW s)) e = weighted D s (face D b e) := by
  rw [face_dot]
  have he : Ico s D = (range D).filter fun i => s ≤ i := by ext;simp [and_comm]
  unfold weighted dot
  rw [he,sum_filter]
  exact sum_congr rfl fun j _ => by unfold tailW invRoot;split <;> ring
theorem harmonic (hs : 0 < s) (hd : s ≤ D) :
    ∑ j ∈ Ico s D, 1/(j:ℝ) ≤ 2*log ((D:ℝ)/s) := by
  have hD := hs.trans_le hd
  rw [log_div (by positivity) (by positivity),
    ← sum_Ico_sub (fun i : ℕ => log (i:ℝ)) hd, mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hs.trans_le (mem_Ico.mp hj).1
  have hjp : 0 < (j:ℝ) := by linarith
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by positivity))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [inv_div]
  field_simp
  linarith
theorem ratio_log (hs : 0 < s) (hD : 0 < D) (hd : D ≤ 5*N) :
    log ((D:ℝ)/s) ≤ 4 + max 0 (log ((N:ℝ)/s)) := by
  have hn : 0 < N := by omega
  have hm : (D:ℝ)/s ≤ 5*((N:ℝ)/s) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)
  refine (log_le_log (by positivity) hm).trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  exact add_le_add (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]) (le_max_right _ _)
theorem tail_sq (hs : 0 < s) (h : s ≤ D) (hd : D ≤ 5*N) :
    energy D (tailW s) ≤ 10*ell N s := by
  have he : Ico s D = (range D).filter fun i => s ≤ i := by ext;simp [and_comm]
  calc
    _ = ∑ j ∈ Ico s D, 1/(j:ℝ) := by
      rw [he,sum_filter]
      exact sum_congr rfl fun j _ => by
        unfold tailW invRoot
        split <;> simp [sq_sqrt]
    _ ≤ _ := (harmonic hs h).trans (by unfold ell;linarith [ratio_log hs (hs.trans_le h) hd, le_max_left (0:ℝ) (log ((N:ℝ)/s))])

end Mimics.Cuts
