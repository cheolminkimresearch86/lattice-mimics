module

public import Mimics.LocalCost

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


theorem residue_self (hm : 0 < M) (y : Fin M) : residue hm y.val = y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [residue_val,Int.emod_eq_of_lt (by omega) (by omega)]

theorem shell_two (Y : Finset (Fin M)) (j : Fin M) (r : ℕ) :
    (Y.filter fun y => sep j y = r).card ≤ 2 := by
  have hm : 0 < M := (Nat.zero_le _).trans_lt j.isLt
  refine (card_le_card (t:={residue hm (j.val-r),residue hm ((j.val:ℤ)+r)}) ?_).trans card_le_two
  intro y hy
  have h := (mem_filter.mp hy).2
  rw [mem_insert,mem_singleton]
  have hd (z : ℤ) : y = residue hm z ↔ (M:ℤ) ∣ (y.val:ℤ)-z :=
    (by rw [← residue_eq hm, residue_self])
  rw [hd,hd]
  unfold sep gapN at h
  have hz (x : ℤ) (hh : x = 0 ∨ x = M ∨ x = -(M:ℤ)) : (M:ℤ) ∣ x := by
    rcases hh with e|e|e <;> rw [e] <;> simp
  by_cases e : (y.val:ℤ) - ((j.val:ℤ)-r) = 0 ∨ (y.val:ℤ) - ((j.val:ℤ)-r) = M ∨
      (y.val:ℤ) - ((j.val:ℤ)-r) = -(M:ℤ)
  · exact Or.inl (hz _ e)
  · exact Or.inr (hz _ (by omega))

theorem inverse_sum (M : ℕ) :
    ∑ i ∈ range M, 1 / (i+1:ℝ)^2 ≤ 2 := by
  have h := bill_sum (by norm_num : (0:ℝ)<1) M
  have hx : 0 < price 1 := by unfold price; positivity
  apply le_of_mul_le_mul_left _ hx
  simp only [mul_sum, mul_one_div]
  rw [mul_comm (price 1) 2]
  exact h

theorem uniform_sum (j : Fin M) (Y : Finset (Fin M)) (hj : j ∉ Y)
    (w : Fin M → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y ∈ Y, |w y| ≤ b/(sep j y:ℝ)^2) :
    |∑ y ∈ Y, w y| ≤ 4*b := by
  have hp (y : Fin M) (hy : y ∈ Y) := sep_pos (show j ≠ y from fun e => hj (e ▸ hy))
  have hi (y : Fin M) (_ : y ∈ Y) : sep j y-1 ∈ range M := by
    rw [mem_range]; have := sep_le j y; have := j.isLt; omega
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_fiberwise_of_maps_to hi]
  calc
    _ ≤ ∑ i ∈ range M, 2*b * (1 / (i+1:ℝ)^2) := by
      refine sum_le_sum fun i _ => ?_
      have he : Y.filter (fun y => sep j y-1 = i) = Y.filter (fun y => sep j y = i+1) := by
        ext y
        simp only [mem_filter]
        exact and_congr_right fun hy => by have := hp y hy;omega
      rw [he]
      calc
        _ ≤ ∑ _y ∈ Y.filter (fun y => sep j y = i+1), b/(i+1:ℝ)^2 := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hy,hs⟩ := mem_filter.mp hy
          simpa only [hs,Nat.cast_add,Nat.cast_one] using h y hy
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one_div,← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_two Y j (i+1)) hb
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (inverse_sum M) hb]

end Mimics.Quad
