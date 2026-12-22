module

public import Mimics.InwardTests

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {d D N : ℕ}
def rootTerm (j : ℕ) := invRoot (j+1)
def overlap (d j : ℕ) := rootTerm j * rootTerm (j+d)
theorem rootTerm_nn (j : ℕ) : 0 ≤ rootTerm j := by unfold rootTerm invRoot;positivity
theorem rootTerm_anti {j k : ℕ} (h : j ≤ k) : rootTerm k ≤ rootTerm j :=
  invRoot_anti (by omega) (by omega)
theorem root_sum (D : ℕ) : ∑ j ∈ range D, rootTerm j ≤ 2*√(D:ℝ) := by
  calc
    _ ≤ ∑ j ∈ range D, 2*(√((j+1:ℕ):ℝ)-√(j:ℝ)) := by
      apply sum_le_sum
      intro j _
      unfold rootTerm invRoot
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith only [sq_sqrt (show 0 ≤ (j:ℝ)+1 by positivity),sq_sqrt (Nat.cast_nonneg j),
        sq_nonneg (√((j:ℝ)+1)-√(j:ℝ))]
    _ = _ := by rw [← mul_sum,sum_range_sub (fun i : ℕ => √(i:ℝ))];simp
theorem overlap_head (d : ℕ) : ∑ j ∈ range (d+1), overlap d j ≤ 2 := by
  calc
    _ ≤ ∑ j ∈ range (d+1), rootTerm j*rootTerm d := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (rootTerm_anti (by omega)) (rootTerm_nn _)
    _ ≤ _ := by
      rw [← sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (root_sum _) (rootTerm_nn _))
      unfold rootTerm invRoot;field_simp;exact le_rfl
theorem overlap_sum (hd : d+1 ≤ D) :
    ∑ j ∈ range D, overlap d j ≤ 2 + 2*log ((D:ℝ)/(d+1)) := by
  have he (j : ℕ) (hj : j ∈ Ico (d+1) D) : overlap d j ≤ 1/(j:ℝ) := by
    have hjp : 0 < j := (Nat.succ_pos _).trans_le (mem_Ico.mp hj).1
    apply le_trans (mul_le_mul (invRoot_anti hjp (by omega : j ≤ j+1))
      (invRoot_anti hjp (by omega : j ≤ j+d+1)) (rootTerm_nn _) (by unfold invRoot;positivity))
    unfold invRoot;rw [← sq,div_pow,sq_sqrt (Nat.cast_nonneg _),one_pow]
  have hu := (sum_le_sum he).trans (harmonic (by omega) hd)
  rw [sum_Ico_eq_sub _ hd,Nat.cast_add,Nat.cast_one] at hu
  linarith only [hu,overlap_head d]

def ratio (N d : ℕ) := ((N:ℝ)+1)/((d:ℝ)+1)
theorem ratio_one (h : d ≤ N) : 1 ≤ ratio N d := by
  unfold ratio;exact (one_le_div (by positivity)).mpr (by gcongr)
theorem overlap_bound (hd : d+1 ≤ D) (hD : D ≤ 5*N) :
    ∑ j ∈ range D, overlap d j ≤ 10 + 2*log (ratio N d) := by
  have hh : (D:ℝ)/(d+1) ≤ 5 * ratio N d := by
    unfold ratio;rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      have : (D:ℝ) ≤ 5*N := by exact_mod_cast hD
      linarith) (by positivity)
  have hp : 0 < D := by omega
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by norm_num) (by unfold ratio;positivity)] at ht
  linarith only [overlap_sum hd,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

end Mimics.Cuts
