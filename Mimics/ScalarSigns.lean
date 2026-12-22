module

public import Mimics.ScalarRoots

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

theorem block_sign (m : ℕ → ℕ) (z : ℕ → ℝ) (j : ℕ) (n : ℕ)
    (hf : ∀ k < n, m k ≠ 0 →
      if k ≤ j then 0 < factor M (z k) j else factor M (z k) j < 0) :
    0 < (-1:ℝ)^(tally m 0 n + tally m 0 (min n (j+1))) * mask M (roots m z n) j := by
  induction n with
  | zero => simp [tally,roots_empty,mask_nil]
  | succ n ih =>
    specialize ih fun k h => hf k (by omega)
    rw [mask_step,tally_end,zero_add]
    by_cases h : n ≤ j
    · rw [min_eq_left (by omega : n ≤ j+1)] at ih
      rw [min_eq_left (by omega : n.succ ≤ j+1),tally_end,zero_add,
        even_sign (by omega)]
      rw [even_sign (by omega)] at ih
      rw [one_mul] at ih ⊢
      by_cases hz : m n = 0
      · simpa [hz] using ih
      have hp := hf n (by omega) hz
      rw [ite_eq_left h] at hp
      exact mul_pos ih (pow_pos hp _)
    · rw [min_eq_right (by omega : j+1 ≤ n)] at ih
      rw [min_eq_right (by omega : j+1 ≤ n.succ),
        Nat.add_right_comm (tally m 0 n) (m n),pow_add _ _ (m n),mul_mul_mul_comm]
      apply mul_pos ih
      rw [← mul_pow]
      by_cases hz : m n = 0
      · simp [hz]
      have hp := hf n (by omega) hz
      rw [ite_eq_right h] at hp
      exact pow_pos (by simpa using hp) _

theorem oriented {m : ℕ → ℕ} {z : ℕ → ℝ} {j s : ℕ} (hj : j < M)
    (hf : ∀ k < M, m k ≠ 0 →
      if k ≤ j then 0 < factor M (z k) j else factor M (z k) j < 0)
    (he : tally m 0 M % 2 = 0) (hs : (tally m 0 (j+1) + s)%2 = 0) :
    0 < (-1:ℝ)^s * mask M (roots m z M) j := by
  have hp := block_sign m z j M hf
  rw [min_eq_right hj,pow_add,even_sign he,one_mul] at hp
  have eq : (-1:ℝ)^tally m 0 (j+1) = (-1:ℝ)^s := by
    calc
      _ = (-1:ℝ)^tally m 0 (j+1) * (-1:ℝ)^(tally m 0 (j+1)+s) := by rw [even_sign hs,mul_one]
      _ = _ := by rw [← pow_add,← add_assoc,pow_add _ _ s,even_sign (by omega),one_mul]
  rwa [eq] at hp

def signLow := (-1:ℝ)^((prev T 0).toNat + extra T 0 + 1)
def signHigh := (-1:ℝ)^(prev T 0).toNat

theorem low_pos (he : M%2 = 0) {j : Fin M} (hj : j ∈ T) :
    0 < signLow T * mask M (low T) j.val := by
  have h := (hit_fin T j).mpr hj
  have hp := (target_parity T h).2
  refine oriented (m := mult T) (z := Nat.cast) j.isLt ?_ (sizes T he).2.1 (by omega)
  intro k hk hm
  have hk' : (k:ℝ) < M := by exact_mod_cast hk
  have hj' : (j.val:ℝ) < M := by exact_mod_cast j.isLt
  have hn : k ≠ j.val := by
    rintro rfl
    exact hm (by simp [mult,h])
  split
  next hl =>
    have hh : (k:ℝ) < j.val := by exact_mod_cast lt_of_le_of_ne hl hn
    exact angle_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  next hl =>
    have hh : (j.val:ℝ) < k := by exact_mod_cast lt_of_not_ge hl
    exact angle_neg (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j.val])

theorem high_pos (he : M%2 = 0) {j : Fin M} (hj : j ∈ T) :
    0 < signHigh T * (-1:ℝ)^j.val * mask M (high T) j.val := by
  rw [signHigh,← pow_add]
  have hp := (target_parity T ((hit_fin T j).mpr hj)).1
  refine oriented (m := mark T) (z := fun k => (k:ℝ)-1/2) j.isLt ?_
    (by rw [marked_turn];exact (sizes T he).1) (by omega)
  intro k hk _
  have hk' : (k:ℝ)+1 ≤ M := by exact_mod_cast hk
  have hj' : (j.val:ℝ)+1 ≤ M := by exact_mod_cast j.isLt
  split
  next hl =>
    have hh : (k:ℝ) ≤ j.val := by exact_mod_cast hl
    exact angle_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  next hl =>
    have hh : (j.val:ℝ)+1 ≤ k := by exact_mod_cast lt_of_not_ge hl
    exact angle_neg (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j.val])

end Mimics.Scalar
