module

public import Mimics.Marginal

@[expose] public section
noncomputable section
namespace Mimics.Labels
open Finset Mimics.Cover Mimics.Thin Mimics.FiniteLaw
open scoped Matrix
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r L : ℕ} {w : Weight ι}

def point (T S : Finset ι) : ℝ := if S = T then 1 else 0

theorem fixed_point (T : Finset ι) : Fixed (point T) T.card where
  nn S := by simp [point];split <;> norm_num
  norm := by simp [point]
  rank S h := by
    have he : S = T := by simpa [point] using h
    rw [he]

theorem point_order (T : Finset ι) (x : Fin r → ι) :
    ordered (point T) x = permMass T x := by
  simp [ordered,point]

theorem perm_sum (T : Finset ι) (hr : r ≤ T.card) :
    ∑ x : Fin r → ι, permMass T x = 1 := by
  simpa only [point_order] using ordered_sum (fixed_point T) hr

omit [Fintype ι] in
theorem perm_own (T : Finset ι) (hr : T.card = r) (x : Fin r → ι) :
    permMass T x = if sitesOf x = T then 1 / (r.factorial : ℝ) else 0 := by
  have he : ((sitesOf x).card = r ∧ sitesOf x ⊆ T) ↔ sitesOf x = T :=
    ⟨fun h => eq_of_subset_of_card_le h.2 (hr.trans h.1.symm).le,
      fun h => by simp [h,hr]⟩
  unfold permMass
  rw [if_congr he rfl rfl,hr,Nat.descFactorial_self]

theorem forget_perm (S T : Finset ι) :
    (∑ x : Fin r → ι with sitesOf x = T,permMass S x) = keep r S T := by
  by_cases h : T ∈ S.powersetCard r
  · obtain ⟨hs,ht⟩ := mem_powersetCard.mp h
    rw [keep,ite_eq_left h]
    have he := perm_sum T ht.ge
    calc
      _ = ∑ x : Fin r → ι, permMass T x * (1 / (S.card.choose r : ℝ)) := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        rw [perm_own T ht]
        by_cases hx : sitesOf x = T
        · simp only [permMass,hx,ht,hs,and_self,ite_true,Nat.descFactorial_eq_factorial_mul_choose,
            Nat.cast_mul]
          ring
        · simp [hx]
      _ = _ := by rw [← sum_mul,he,one_mul]
  · rw [keep,ite_eq_right h]
    refine sum_eq_zero fun x hx => ?_
    have hn : ¬ (T.card = r ∧ T ⊆ S) :=
      fun hh => h (mem_powersetCard.mpr ⟨hh.2,hh.1⟩)
    rw [permMass,(mem_filter.mp hx).2,ite_eq_right hn]

theorem targets (w : Weight ι) (r : ℕ) (T : Finset ι) :
    (∑ x : Fin r → ι with sitesOf x = T,ordered w x) = subsample w r T := by
  unfold ordered subsample
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum,forget_perm]

end Mimics.Labels
