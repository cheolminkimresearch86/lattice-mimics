module

public import Mimics.ArcBalance

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

theorem color_mod (j : ℕ) : (color j).toNat = j % 2 := by
  simp only [color,Nat.odd_iff]
  by_cases h : j % 2 = 1
  · simp [h]
  · rw [show j%2 = 0 by omega]
    rfl

theorem mark_parity (j : ℕ) :
    (tally (mark T) 0 j + (prev T 0).toNat) % 2 = (prev T j).toNat := by
  induction j with
  | zero => cases prev T 0 <;> simp [tally]
  | succ j ih =>
    rw [tally_end,zero_add,prev_step,mark]
    cases hit T j with
    | false => simpa using ih
    | true =>
      cases h : prev T j <;> cases color j <;> simp [h,edge] at ih ⊢ <;> omega

theorem sizes (he : M%2 = 0) :
    oddCount T % 2 = 0 ∧ tally (mult T) 0 M % 2 = 0 ∧ oddCount T ≤ M := by
  have h := mark_parity T M
  have hp := prev_period T he 0
  rw [zero_add] at hp
  rw [hp,marked_turn] at h
  have := totals T he
  omega

theorem target_parity {j : ℕ} (hj : hit T j = true) :
    (tally (mark T) 0 (j+1) + (prev T 0).toNat + j) % 2 = 0 ∧
    (tally (mult T) 0 (j+1) + (prev T 0).toNat + extra T 0 + 1) % 2 = 0 := by
  have h := mark_parity T (j+1)
  rw [prev_step,ite_eq_left hj,color_mod] at h
  have hb := tally_balance T 0 (j+1)
  rw [zero_add,target_extra T hj] at hb
  omega

def Gap (a d : ℕ) : Prop :=
  0 < d ∧ hit T a = true ∧ hit T (a+d) = true ∧
  ∀ k, 0 < k → k < d → hit T (a+k) = false

theorem carry_through {a n : ℕ} (h : hit T a = true)
    (hs : ∀ k, 0 < k → k ≤ n → hit T (a+k) = false) :
    prev T (a+n+1) = color a := by
  induction n with
  | zero => simp [prev_step,h]
  | succ n ih =>
    rw [prev_step, hs _ (by omega) le_rfl,ite_eq_right (by decide)]
    exact ih fun k hk hl => hs k hk (by omega)

theorem gap_mark {a d : ℕ} (hg : Gap T a d) :
    mark T (a+d) = d%2 ∧ extra T (a+d) = 1 - d%2 := by
  obtain ⟨hd,ha,hb,hs⟩ := hg
  have hp : prev T (a+d) = color a := by
    rw [show a+d = a+(d-1)+1 by omega]
    exact carry_through T ha fun k hk hl => hs k hk (by omega)
  have h1 := color_mod a
  have h2 := color_mod (a+d)
  simp only [extra,mark,hb,ite_true,hp,edge]
  cases h : color a <;> cases g : color (a+d) <;>
    simp [h,g] at h1 h2 ⊢ <;> omega

theorem gap_root {a d : ℕ} (hg : Gap T a d) {k : ℕ} (hk : 0 < k) (hl : k < d) :
    mult T (a+k) = 1 + if k+1 = d then 1-d%2 else 0 := by
  rw [mult,hg.2.2.2 k hk hl]
  simp only [Bool.false_eq_true,ite_false,add_assoc]
  split
  next e => rw [e,(gap_mark T hg).2]
  next e => simp [extra,hg.2.2.2 (k+1) (by omega) (by omega)]

end Mimics.Scalar
