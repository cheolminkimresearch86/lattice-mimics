module

public import Mimics.TestProbability

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

variable {α : Type} [Fintype α] {v : α → ℝ} {e : α → ℕ → ℝ} {D N i : ℕ}
def Aligned (N D : ℕ) (f : ℕ → ℝ) :=
  ∀ i : ℕ, 2^i ≤ D → ∀ q : ℕ, |mass f (q*2^i) (2^i)| ≤ band N (2^i) q
def Tails (N D : ℕ) (f : ℕ → ℝ) :=
  ∀ i : ℕ, 2^i ≤ D → |weighted D (2^i) f| ≤ cutoff N (2^i)
def Tested (N D : ℕ) (f : ℕ → ℝ) :=
  ∀ b, Aligned N D (face D b f) ∧ Tails N D (face D b f)
theorem band_pos (N s q : ℕ) : 0 ≤ band N s q := by unfold band;positivity
theorem at_scale (h : Fluct N D v e) (b : Bool) (hi : i ≤ Nat.log 2 D) :
    Pr v (fun x => ∃ q, band N (2^i) q < |mass (face D b (e x)) (q*2^i) (2^i)|) ≤
    1/64*quota (Nat.log 2 D-i) := by
  apply le_trans _ (mul_le_of_le_one_right (mul_nonneg (by norm_num) (quota_pos _)) (quota_sum D))
  rw [mul_sum]
  apply pr_bound h.law _ _ _ (fun q _ => block_probability h b hi q)
  rintro x ⟨q,hq⟩
  refine ⟨q,mem_range.mpr ?_,hq⟩
  by_contra! hq'
  have he : mass (face D b (e x)) (q*2^i) (2^i) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := hq'.trans ((Nat.le_mul_of_pos_right q (by positivity : 0<2^i)).trans (mem_Ico.mp hj).1)
    simp [face,not_lt.mpr hj']
  rw [he,abs_zero] at hq
  exact (band_pos _ _ _).not_gt hq
theorem across_scales (hv : Law v) {A : ℕ → α → Prop} {B : α → Prop}
    (h : ∀ i ≤ Nat.log 2 D, Pr v (A i) ≤ 1/64*quota (Nat.log 2 D-i))
    (hB : ∀ x, B x → ∃ i, 2^i ≤ D ∧ A i x) : Pr v B ≤ 1/64 := by
  apply le_trans _ (mul_le_of_le_one_right (by norm_num) (backwards (Nat.log 2 D)))
  rw [mul_sum]
  apply pr_bound hv _ A _ (fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  intro x hx
  obtain ⟨i,hi,ha⟩ := hB x hx
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hi)),ha⟩
theorem test_end (h : Fluct N D v e) (b : Bool) :
    Pr v (fun x => ¬ (Aligned N D (face D b (e x)) ∧ Tails N D (face D b (e x)))) ≤ 1/32 := by
  have ha : Pr v (fun x => ¬ Aligned N D (face D b (e x))) ≤ 1/64 := by
    refine across_scales h.law (D:=D) (A:=fun i x => ∃ q, band N (2^i) q <
      |mass (face D b (e x)) (q*2^i) (2^i)|) (fun _ hi => at_scale h b hi) ?_
    intro x hx;unfold Aligned at hx;push Not at hx;exact hx
  have ht : Pr v (fun x => ¬ Tails N D (face D b (e x))) ≤ 1/64 := by
    refine across_scales h.law (D:=D) (A:=fun i x => cutoff N (2^i) <
      |weighted D (2^i) (face D b (e x))|) (fun _ hi => tail_probability h b hi) ?_
    intro x hx;unfold Tails at hx;push Not at hx;exact hx
  exact (badPr h.law _ _ _ (fun _ hx hy => not_not.mpr ⟨not_not.mp hx,not_not.mp hy⟩)).trans
    ((add_le_add ha ht).trans (by norm_num))
theorem tested_good (h : Fluct N D v e) :
    Pr v (fun x => ¬ Tested N D (e x)) ≤ 1/16 := by
  refine (badPr h.law _ _ _ ?_).trans ((add_le_add (test_end h false) (test_end h true)).trans (by norm_num))
  intro x hx hy
  apply not_not.mpr
  intro b;cases b;exact not_not.mp hx;exact not_not.mp hy

end Mimics.Cuts
