module

public import Mimics.ArcAll
public import Mimics.ScalarRoots
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ} (T : Finset (Fin M))

/-- The representative of a marked point immediately before the residue r
is r - 1/2, including -1/2 at the cut. -/
def half (r : ℕ) := (r:ℝ) - 1/2

def halfArc (M a n : ℕ) :=
  (range n).image fun j => half ((a+j)%M)

theorem half_inj : Function.Injective half := by
  intro i j h
  unfold half at h
  exact_mod_cast sub_left_inj.mp h

theorem half_mem {r : ℕ} (hr : r < M) :
    half r ∈ high T ↔ mark T r = 1 := by
  rw [high,root_mem]
  constructor
  · rintro ⟨k,_,hk,h⟩
    have he : k = r := half_inj h
    have := mark_le T k
    subst k
    omega
  · intro h
    exact ⟨r,hr,by omega,rfl⟩

theorem mark_mod (he : M%2 = 0) (j : ℕ) : mark T (j%M) = mark T j := by
  have h (k : ℕ) : mark T (j%M + M*k) = mark T (j%M) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,mark_period T he,ih]
  simpa only [Nat.mod_add_div] using (h (j/M)).symm

theorem half_in_arc (he : M%2 = 0) (hm : 0 < M) (a n : ℕ) (hn : n ≤ M) :
    ((high T).toFinset ∩ halfArc M a n).card = tally (mark T) a n := by
  have hk : (high T).toFinset ∩ halfArc M a n =
      ((range n).filter fun j => mark T (a+j) = 1).image (fun j => half ((a+j)%M)) := by
    ext x
    simp only [mem_inter,List.mem_toFinset,halfArc,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨hh,j,hj,rfl⟩
      rw [half_mem T (Nat.mod_lt _ hm),mark_mod T he] at hh
      exact ⟨j,⟨hj,hh⟩,rfl⟩
    · rintro ⟨j,⟨hj,hx⟩,rfl⟩
      refine ⟨?_,j,hj,rfl⟩
      rwa [half_mem T (Nat.mod_lt _ hm),mark_mod T he]
  rw [hk,count_endpoints,card_image_of_injOn]
  intro j hj k hk h
  have e : a+j ≡ a+k [MOD M] := half_inj h
  apply (Nat.ModEq.add_left_cancel' a e).eq_of_lt_of_lt
  · exact (mem_range.mp (mem_filter.mp hj).1).trans_le hn
  · exact (mem_range.mp (mem_filter.mp hk).1).trans_le hn

theorem high_nodup (he : M%2 = 0) (hm : 0 < M) : (high T).Nodup := by
  have h := half_in_arc T he hm 0 M le_rfl
  rw [marked_turn,← high_size] at h
  have hh : (high T).toFinset.card = (high T).length :=
    le_antisymm (List.toFinset_card_le _) (h.ge.trans (card_le_card inter_subset_left))
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (⟦high T⟧ : Multiset ℝ))).mp hh

end Mimics.Scalar
