module

public import Mimics.Subsample

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

def sitesOf (x : Fin r → ι) := univ.image x

def permMass (S : Finset ι) (x : Fin r → ι) : ℝ :=
  if (sitesOf x).card = r ∧ sitesOf x ⊆ S then 1 / (S.card.descFactorial r : ℝ) else 0

def ordered (w : Weight ι) (x : Fin r → ι) : ℝ := ∑ S,w S * permMass S x

omit [Fintype ι] in
theorem cons_set (x : Fin r → ι) (a : ι) :
    sitesOf (Fin.cons a x : Fin (r+1) → ι) = insert a (sitesOf x) := by
  ext i
  simp [sitesOf,Fin.exists_fin_succ,eq_comm]

omit [Fintype ι] in
theorem size_sites (x : Fin r → ι) : (sitesOf x).card ≤ r := by
  simpa [sitesOf] using (card_image_le (s := univ) (f := x))

omit [Fintype ι] in
theorem cons_ok (S : Finset ι) (x : Fin r → ι) (a : ι) :
    ((insert a (sitesOf x)).card = r+1 ∧ insert a (sitesOf x) ⊆ S) ↔
    ((sitesOf x).card = r ∧ sitesOf x ⊆ S) ∧ a ∈ S \ sitesOf x := by
  have := size_sites x
  by_cases h : a ∈ sitesOf x
  · simp [h,insert_eq_of_mem h,show (sitesOf x).card ≠ r+1 by omega]
  · simp [card_insert_of_notMem h,h,insert_subset_iff]
    tauto

theorem perm_step {S : Finset ι} (hr : r < S.card) (x : Fin r → ι) :
    (∑ a : ι, permMass S (Fin.cons a x : Fin (r+1) → ι)) = permMass S x := by
  simp_rw [permMass,cons_set,cons_ok]
  by_cases h : (sitesOf x).card = r ∧ sitesOf x ⊆ S
  · simp_rw [ite_eq_left h, h, true_and]
    rw [sum_ite_mem,univ_inter,sum_const,card_sdiff_of_subset h.2,h.1,
      nsmul_eq_mul,Nat.descFactorial_succ,Nat.cast_mul]
    have hn : ((S.card-r:ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul,one_div]
  · simp [h]

theorem drop_first (hw : Fixed w L) (hr : r < L) (x : Fin r → ι) :
    (∑ a : ι, ordered w (Fin.cons a x : Fin (r+1) → ι)) = ordered w x := by
  unfold ordered
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  by_cases h : w S = 0
  · simp [h]
  · rw [perm_step (hr.trans_eq (hw.rank S h).symm)]

theorem ordered_nonneg (hw : Fixed w L) (x : Fin r → ι) : 0 ≤ ordered w x := by
  refine sum_nonneg fun S _ => mul_nonneg (hw.nn S) ?_
  unfold permMass
  split <;> positivity

theorem ordered_sum (hw : Fixed w L) (hr : r ≤ L) : ∑ x : Fin r → ι, ordered w x = 1 := by
  induction r with
  | zero => simpa [ordered,permMass,sitesOf] using hw.norm
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)), Fintype.sum_prod_type,
      sum_comm]
    simp only [Fin.consEquiv_apply,drop_first hw (show n < L by omega)]
    exact ih (by omega)

end Mimics.Labels
