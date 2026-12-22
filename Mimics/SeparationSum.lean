module

public import Mimics.MixedTilt

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {N i : ℕ} {H : ℝ}
theorem weight_pos (N d : ℕ) : 0 ≤ weight N d := (exp_pos _).le
theorem weight_eq (N d : ℕ) : weight N d = √((N+1:ℕ):ℝ)*rootTerm d := by
  unfold weight
  rw [← log_sqrt (by unfold ratio;positivity : 0 ≤ ratio N d),exp_log (by unfold ratio;positivity)]
  unfold ratio rootTerm invRoot;push_cast
  rw [sqrt_div (by positivity)]
  ring
theorem sum_weights (N : ℕ) :
    ∑ d ∈ range (N+1), weight N d ≤ 2*((N:ℝ)+1) := by
  simp_rw [weight_eq]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (root_sum _) (sqrt_nonneg _)).trans
  rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,← sq,sq_sqrt (Nat.cast_nonneg _)]
  push_cast;exact le_rfl
theorem span_sum (hi : i ∈ range (N+1)) :
    ∑ j ∈ range (N+1), weight N (span (N+i) (N+j)) ≤ 4*((N:ℝ)+1) := by
  let f := fun j => span (N+i) (N+j)
  have hx := mem_range.mp hi
  have aux (S : Finset ℕ) (hs : S ⊆ range (N+1)) (hinj : Set.InjOn f S) :
      ∑ j ∈ S, weight N (f j) ≤ 2*((N:ℝ)+1) := by
    rw [← sum_image hinj]
    have hsub : S.image f ⊆ range (N+1) := by
      intro d hd;obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      have := mem_range.mp (hs hj);rw [mem_range];unfold f span;omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_pos _ _)).trans (sum_weights _)
  rw [← sum_filter_add_sum_filter_not (range (N+1)) (fun j => j ≤ i)]
  have h1 := aux _ (filter_subset (fun j => j ≤ i) (range (N+1))) (by
    intro j hj k hk he
    have hj' := (mem_filter.mp hj).2;have hk' := (mem_filter.mp hk).2
    unfold f span at he;omega)
  have h2 := aux _ (filter_subset (fun j => ¬ j ≤ i) (range (N+1))) (by
    intro j hj k hk he
    have hj' := (mem_filter.mp hj).2;have hk' := (mem_filter.mp hk).2
    unfold f span at he;omega)
  exact (add_le_add h1 h2).trans (by linarith)

theorem mixed_budget (hH : 1 ≤ H) (N : ℕ) :
    ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
       exp (2*H^2)*weight N (span (N+i) (N+j)) ≤
    3*((N:ℝ)+1)^2*exp (4*H^2) := by
  simp_rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => span_sum (N:=N) hi)) (exp_pos _).le)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  have h1 : 2 ≤ exp (2*H^2) := by nlinarith [add_one_le_exp (2*H^2)]
  have h2 : 4*exp (2*H^2) ≤ 3*exp (4*H^2) := by
    rw [show 4*H^2=2*H^2+2*H^2 by ring,exp_add];nlinarith
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg ((N:ℝ)+1))]

end Mimics.Cuts
