module

public import Mimics.MixedSum

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {D N d n : ℕ} {H u : ℝ}
def cost (u : ℝ) (d j : ℕ) := u^2 + 2*u*rootTerm j + overlap d j
theorem cost_nn (h : 0 ≤ u) (d j : ℕ) : 0 ≤ cost u d j :=
  add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (rootTerm_nn _)))
    (mul_nonneg (rootTerm_nn _) (rootTerm_nn _))
theorem profile_cost (hu : 0 ≤ u) (d j : ℕ) :
    (u + 1/(2*√((j:ℝ)+1)))*(u + 1/(2*√(((j+d:ℕ):ℝ)+1))) ≤ cost u d j := by
  have hh (k : ℕ) : 1/(2*√((k:ℝ)+1)) ≤ rootTerm k := by
    unfold rootTerm invRoot;push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith [sqrt_nonneg ((k:ℝ)+1)])
  refine le_trans (mul_le_mul (add_le_add le_rfl (hh j)) (add_le_add le_rfl (hh (j+d)))
    (by positivity) (add_nonneg hu (rootTerm_nn _))) ?_
  unfold cost overlap
  linarith only [mul_le_mul_of_nonneg_left (rootTerm_anti (Nat.le_add_right j d)) hu]

theorem reflect_depth (n : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range (len n), g (depth n j) ≤ 2*∑ j ∈ range (len n), g j := by
  rw [two_mul,← sum_range_reflect g (len n)] -- rewrite both equal sums, then recover one
  have he : ∑ j ∈ range (len n), g (len n-1-j) = ∑ j ∈ range (len n), g j :=
    sum_range_reflect _ _
  calc
    _ ≤ ∑ j ∈ range (len n), (g j+g (len n-1-j)) := by
      apply sum_le_sum
      intro j _
      simp only [len,Nat.add_sub_cancel,depth,min_def]
      split
      · exact le_add_of_nonneg_right (hg _)
      · exact le_add_of_nonneg_left (hg _)
    _ = _ := by rw [sum_add_distrib,he]

theorem constant_cost (hN : 0 < N) (hD : D ≤ 5*N) (hH : 1 ≤ H) :
    D*(H/√(N:ℝ))^2 + 2*(H/√(N:ℝ))*(2*√(D:ℝ)) ≤ 17*H^2 := by
  have hd : (D:ℝ) ≤ 5*N := by exact_mod_cast hD
  have hp : 0 < H := by linarith
  have ht : √(D:ℝ) ≤ 3*√(N:ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
      (by norm_num : (0:ℝ)≤2)) (by positivity)))
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  have he : 5*(N:ℝ)*(H^2/N) + 2*(H/√(N:ℝ))*(2*(3*√(N:ℝ))) = 5*H^2+12*H := by
    field_simp;ring
  rw [he];nlinarith

theorem mixed_profile (hN : 0<N) (hD : len n ≤ 5*N) (hH : 1 ≤ H)
    (hd : d+1 ≤ len n) (hd' : d ≤ N) :
    (∑ j ∈ range (len n), cost (H/√(N:ℝ)) d (depth n j)) / 256 ≤
      2*H^2 + log (ratio N d)/2 := by
  let u := H/√(N:ℝ)
  have hu : 0 ≤ u := div_nonneg (by linarith) (sqrt_nonneg _)
  have he : ∑ j ∈ range (len n), cost u d j =
      (len n:ℝ)*u^2 + 2*u*∑ j ∈ range (len n), rootTerm j +
      ∑ j ∈ range (len n), overlap d j := by
    simp [cost,sum_add_distrib,mul_sum]
  have hc : (len n:ℝ)*u^2 + 2*u*∑ j ∈ range (len n), rootTerm j ≤ 17*H^2 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (root_sum _) (by positivity))).trans
      (constant_cost hN hD hH)
  have ht := reflect_depth n (cost u d) (cost_nn hu d)
  rw [he] at ht
  change (∑ j ∈ range (len n), cost u d (depth n j))/256 ≤ _
  nlinarith only [ht,add_le_add hc (overlap_bound hd hD),hH,log_nonneg (ratio_one hd')]

end Mimics.Cuts
