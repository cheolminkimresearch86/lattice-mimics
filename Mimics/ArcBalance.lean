module

public import Mimics.ArcWalk

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

/-- Odd and even incoming gaps at a target are marked separately. -/
def mark (j : ℕ) := if hit T j then edge (some (prev T j)) (some (color j)) else 0
def extra (j : ℕ) := if hit T j then 1 - mark T j else 0

/-- The doubled site is the last interior site of an even gap. -/
def mult (j : ℕ) := if hit T j then 0 else 1 + extra T (j+1)

def tally (f : ℕ → ℕ) (a n : ℕ) := ∑ j ∈ range n, f (a+j)

def oddCount := circuit (Parity.read M T)

theorem tally_tail (f : ℕ → ℕ) (a n : ℕ) :
    tally f a (n+1) = f a + tally f (a+1) n := by
  rw [tally, sum_range_succ',tally,Nat.add_zero,add_comm]
  simp only [Nat.add_right_comm a 1,← Nat.add_assoc]

theorem tally_end (f : ℕ → ℕ) (a n : ℕ) :
    tally f a (n+1) = tally f a n + f (a+n) := sum_range_succ _ _

theorem mark_le (j : ℕ) : mark T j ≤ 1 := by
  simp only [mark,edge]
  split_ifs <;> decide

theorem extra_le (j : ℕ) : extra T j ≤ 1 := by
  unfold extra
  split <;> omega

theorem target_extra {j : ℕ} (hj : hit T j = true) : extra T (j+1) = 0 := by
  simp only [extra,mark,prev_step,hj,ite_true,color_succ,edge]
  cases color j <;> cases hit T (j+1) <;> rfl

theorem balance (j : ℕ) : mult T j + mark T j + extra T j = 1 + extra T (j+1) := by
  cases h : hit T j with
  | false => simp [mult,mark,extra,h]
  | true =>
    rw [target_extra T h]
    have := mark_le T j
    rw [mult, ite_eq_left h,show extra T j = 1 - mark T j by simp [extra,h]]
    omega

theorem tally_balance (a n : ℕ) :
    tally (mult T) a n + tally (mark T) a n + extra T a = n + extra T (a+n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally_end,tally_end]
    have := balance T (a+n)
    rw [← Nat.add_assoc a n 1]
    omega

theorem mark_walk (a n : ℕ) :
    tally (mark T) a n = steps (some (prev T a)) none (arc T a n) := by
  induction n generalizing a with
  | zero => simp [tally,arc_nil,steps_nil,edge]
  | succ n ih =>
    rw [tally_tail,ih,arc_cons,prev_step,mark]
    split
    · rw [steps_cons]
    · simp

theorem marked_turn : tally (mark T) 0 M = oddCount T := by
  rw [mark_walk,arc_turn,prev_zero,close_steps]
  rfl

theorem extra_period (he : M%2 = 0) (j : ℕ) : extra T (j+M) = extra T j := by
  simp only [extra,mark,prev_period T he,color_period he,hit_period]

theorem mult_period (he : M%2 = 0) (j : ℕ) : mult T (j+M) = mult T j := by
  rw [mult,mult,hit_period,show j+M+1 = j+1+M by omega,extra_period T he]

theorem mark_period (he : M%2 = 0) (j : ℕ) : mark T (j+M) = mark T j := by
  simp only [mark,prev_period T he,color_period he,hit_period]

theorem totals (he : M%2 = 0) :
    tally (mult T) 0 M + oddCount T = M := by
  have h := tally_balance T 0 M
  rw [marked_turn,extra_period T he] at h
  omega

end Mimics.Scalar
