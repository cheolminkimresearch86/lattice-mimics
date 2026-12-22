module

public import Mimics.CutPattern

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open Mimics.Parity Mimics.Scalar
open scoped Classical
variable {n j : ℕ}
theorem head_iff {M : ℕ} (T : Finset (Fin M)) (a l : ℕ) (b : Bool) :
    (arc T a l).head? = some b ↔
    ∃ k, a ≤ k ∧ k < a+l ∧ hit T k = true ∧ color k = b ∧
       ∀ u, a ≤ u → u < k → hit T u = false := by
  induction l generalizing a with
  | zero =>
    rw [arc_nil];simp only [List.head?_nil,reduceCtorEq,false_iff]
    rintro ⟨k,h1,h2,_⟩;omega
  | succ l ih =>
    rw [arc_cons]
    by_cases hh : hit T a = true
    · rw [ite_eq_left hh,List.head?_cons,Option.some.injEq]
      constructor
      · intro hb;exact ⟨a,le_rfl,by omega,hh,hb,fun u h1 h2 => by omega⟩
      · rintro ⟨k,h1,_,_,hk,hf⟩
        rcases h1.eq_or_lt with rfl|ht
        · exact hk
        · exact False.elim (by have := hf a le_rfl ht; simp [hh] at this)
    · rw [ite_eq_right hh,ih]
      constructor
      · rintro ⟨k,h1,h2,h3,h4,h5⟩
        refine ⟨k,by omega,by omega,h3,h4,?_⟩
        intro u hu hu'
        rcases hu.eq_or_lt with rfl|ht
        · exact Bool.eq_false_iff.mpr hh
        · exact h5 u ht hu'
      · rintro ⟨k,h1,h2,h3,h4,h5⟩
        exact ⟨k,by by_contra! ht;exact hh (by rwa [show a=k by omega]),
          by omega,h3,h4,fun u hu => h5 u (by omega)⟩
def OddPair (n : ℕ) (X : Counts) (j : ℕ) :=
  X ((j:ℤ)-n) = 1 ∧ ∃ k : ℕ, j < k ∧ k < len n ∧ X ((k:ℤ)-n) = 1 ∧ Odd (k-j) ∧
    ∀ u : ℕ, j < u → u < k → X ((u:ℤ)-n) ≠ 1
theorem opposite {j k : ℕ} (h : j ≤ k) :
    color k = (!color j) ↔ Odd (k-j) := by
  have he := Quad.color_add j (k-j)
  rw [Nat.add_sub_of_le h] at he
  rw [he]
  cases ht : color j <;> simp [color]
theorem odd_indicator (X : Counts) (hj : j < len n) :
    oddStart n X j = ind (OddPair n X j) := by
  have he : (arc (window n X) (j+1) (len n-(j+1))).head? = some (!color j) ↔
      ∃ k : ℕ, j < k ∧ k < len n ∧ X ((k:ℤ)-n) = 1 ∧ Odd (k-j) ∧
        ∀ u : ℕ, j < u → u < k → X ((u:ℤ)-n) ≠ 1 := by
    rw [head_iff,Nat.add_sub_of_le hj]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    apply and_congr_right
    intro hk'
    rw [opposite (by omega),window_hit X hk',decide_eq_true_eq]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    apply forall_congr'
    intro u
    apply forall_congr'
    intro _
    apply forall_congr'
    intro hu
    rw [window_hit X (hu.trans hk'),decide_eq_false_iff_not]
  unfold oddStart OddPair ind
  simp only [← he]
  split_ifs with hh hh'
  · rw [hh'.2];cases color j <;> simp [edge]
  · have hn := fun h => hh' ⟨hh,h⟩
    revert hn
    cases color j <;> cases (arc (window n X) (j+1) (len n-(j+1))).head? with
    | none => simp [edge]
    | some b => cases b <;> simp [edge]
  · tauto
  · rfl

end Mimics.Cuts
