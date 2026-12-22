module

public import Mimics.Weighted
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {z : ℤ → E} {C : ℝ}

def weightMass := ∑' n : ℤ, Tail.weight n

theorem row_weight (s : Finset ℤ) (m : ℤ) :
    ∑ n ∈ s,Tail.weight (n-m) ≤ weightMass := by
  rw [← sum_image (f := Tail.weight) (g := fun n => n-m) (by
    intro a _ b _ h
    exact sub_left_inj.mp h)]
  exact Tail.weight_summable.sum_le_tsum _ (fun i _ => Tail.weight_nn i)

theorem row_norm (s : Finset ℤ) (hc : 0 ≤ C)
    (h : ∀ i j, ‖⟪z i,z j⟫_ℂ‖ ≤ C * Tail.weight (i-j)) (j : ℤ) :
    ∑ i ∈ s, ‖⟪z i,z j⟫_ℂ‖ ≤ C * weightMass := by
  calc
    _ ≤ ∑ i ∈ s,C * Tail.weight (i-j) := sum_le_sum fun i _ => h i j
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (row_weight s j) hc

theorem gram_pair (x y : E) (a b : ℂ) :
    2*‖⟪a • x,b • y⟫_ℂ‖ ≤
      ‖a‖^2 * ‖⟪y,x⟫_ℂ‖ + ‖b‖^2 * ‖⟪x,y⟫_ℂ‖ := by
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    norm_inner_symm y x]
  nlinarith [mul_nonneg (sq_nonneg (‖a‖-‖b‖)) (norm_nonneg ⟪x,y⟫_ℂ)]

theorem synthesis (s : Finset ℤ) (hc : 0 ≤ C)
    (h : ∀ i j, ‖⟪z i,z j⟫_ℂ‖ ≤ C * Tail.weight (i-j)) (u : ℤ → ℂ) :
    ‖∑ i ∈ s, u i • z i‖^2 ≤ (∑ i ∈ s, ‖u i‖^2) * (C * weightMass) := by
  let v (i : ℤ) := u i • z i
  let A (i j : ℤ) := ‖u i‖^2 * ‖⟪z j,z i⟫_ℂ‖
  have ha : ∑ i ∈ s, ∑ j ∈ s, A i j ≤ (∑ i ∈ s, ‖u i‖^2) * (C * weightMass) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold A
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row_norm s hc h i) (sq_nonneg _)
  have hd : ‖∑ i ∈ s,v i‖^2 ≤ ∑ i ∈ s,∑ j ∈ s,‖⟪v i,v j⟫_ℂ‖ := by
    have he : ‖∑ i ∈ s,v i‖^2 = ‖⟪∑ i ∈ s,v i,∑ j ∈ s,v j⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    rw [he,sum_inner]
    simp_rw [inner_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
  have hb : 2*(∑ i ∈ s,∑ j ∈ s,‖⟪v i,v j⟫_ℂ‖) ≤
      ∑ i ∈ s, ∑ j ∈ s, (A i j + A j i) := by
    simp_rw [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => gram_pair _ _ _ _
  simp_rw [sum_add_distrib] at hb
  rw [sum_comm (f := fun i j => A j i)] at hb
  change ‖∑ i ∈ s,v i‖^2 ≤ _
  linarith

end Mimics.Alignment
