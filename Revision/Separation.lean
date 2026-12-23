module
public import Mimics.SevenMixed
@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 1150000
variable {N d n D : ℕ} {H : ℝ}

/-- S5, the displayed summand with k = j+1. -/
theorem overlap_as_root (d j : ℕ) :
    overlap d j = 1 / √(((j:ℝ)+1)*(j+1+d:ℝ)) := by
  rw [overlap,rootTerm,rootTerm,invRoot,invRoot,div_mul_div_comm,one_mul,
    ←sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  rw [add_right_comm (j:ℝ) d 1]

theorem sharp_overlap (hd : d+1 ≤ D) :
    ∑ j ∈ range D, overlap d j ≤ 2 + log ((D:ℝ)/(d+1)) := by
  have he (j : ℕ) (hj : j ∈ Ico (d+1) D) :
      overlap d j ≤ log ((j+1:ℕ):ℝ) - log (j:ℝ) := by
    have hp : 0 < j := (Nat.succ_pos _).trans_le (mem_Ico.mp hj).1
    have hu := mul_le_mul_of_nonneg_left (rootTerm_anti (Nat.le_add_right j d)) (rootTerm_nn j)
    change overlap d j ≤ rootTerm j * rootTerm j at hu
    unfold rootTerm invRoot at hu
    rw [←sq,div_pow,sq_sqrt (Nat.cast_nonneg _),one_pow] at hu
    apply hu.trans
    have hx := log_le_sub_one_of_pos (show 0 < (j:ℝ)/((j+1:ℕ):ℝ) by positivity)
    rw [log_div (by positivity) (by positivity)] at hx
    have hy : (j:ℝ)/((j+1:ℕ):ℝ) - 1 = -(1 / ((j+1:ℕ):ℝ)) := by
      push_cast;field_simp;ring
    linarith
  have ht := sum_le_sum he
  rw [sum_Ico_eq_sub _ hd, sum_Ico_eq_sub _ hd,
    sum_range_sub (fun j : ℕ => log (j:ℝ)), sum_range_sub (fun j : ℕ => log (j:ℝ)),
    Nat.cast_add,Nat.cast_one] at ht
  have hD : 0 < D := by omega
  rw [log_div (by positivity) (by positivity)]
  linarith only [ht,overlap_head d]

theorem two_sides (h : n ≤ 2*N) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range (len n), g (depth n j) ≤ 2*∑ j ∈ range (2*N+1), g j := by
  let v (j : ℕ) := if j < 2*N+1 then g j else 0
  have hp (j : ℕ) : 0 ≤ v j := by unfold v;split <;> simp [hg]
  have hs : ∑ j ∈ range (len n), g (depth n j) =
      ∑ j ∈ range (len n), v (depth n j) :=
    sum_congr rfl fun j _ => (ite_eq_left (by unfold depth;omega : depth n j < 2*N+1)).symm
  rw [hs]
  apply (reflect_depth n v hp).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold v
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hg j)
  exact fun j hj => mem_range.mpr (mem_filter.mp hj).2

/-- The explicit bound immediately before the overlap sum is split at d+1. -/
theorem separated_cost (hN : 0<N) (hn : n ≤ 2*N) (hH : 1 ≤ H) :
    (∑ j ∈ range (len n), cost (H/√(N:ℝ)) d (depth n j)) / 64 ≤
      5*H^2 + 4*√3*H + (1/2)*∑ j ∈ range (2*N+1), overlap d j := by
  let u := H/√(N:ℝ)
  have hu : 0 ≤ u := div_nonneg (by linarith) (sqrt_nonneg _)
  have he : ∑ j ∈ range (2*N+1), cost u d j =
      ((2*N+1:ℕ):ℝ)*u^2 + 2*u*∑ j ∈ range (2*N+1), rootTerm j +
      ∑ j ∈ range (2*N+1), overlap d j := by
    simp [cost,sum_add_distrib,mul_sum]
  have hc : ((2*N+1:ℕ):ℝ)*u^2 + 2*u*∑ j ∈ range (2*N+1), rootTerm j ≤ 17*H^2 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (root_sum _) (by positivity))).trans
      (constant_cost hN (by omega) hH)
  have ht := two_sides hn (cost u d) (cost_nn hu d)
  rw [he] at ht
  have h0 : 0 ≤ ∑ j ∈ range (2*N+1), overlap d j :=
    sum_nonneg fun _ _ => mul_nonneg (rootTerm_nn _) (rootTerm_nn _)
  have h1 : 0 ≤ √3 * H := by
    have : 0 < H := by linarith
    positivity
  change (∑ j ∈ range (len n), cost u d (depth n j)) / 64 ≤ _
  nlinarith only [ht,hc,h0,h1,sq_nonneg H]
end Mimics.Cuts
