module

public import Mimics.ArcBalance

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

theorem arc_marks (a n : ℕ) :
    line (arc T a n) ≤ tally (mark T) a n ∧
    tally (mark T) a n + extra T a ≤ line (arc T a n) + 1 := by
  rw [mark_walk]
  cases n with
  | zero =>
    simp only [arc_nil,line,steps_nil,edge,zero_add]
    exact ⟨le_rfl,extra_le T a⟩
  | succ n =>
    rw [arc_cons]
    split
    next ha =>
      simp only [line,steps_cons,edge,extra,mark,ha,ite_true]
      split <;> omega
    next ha =>
      rw [show extra T a = 0 by simp [extra,ha]]
      cases arc T (a+1) n with
      | nil => simp [line,steps_nil,edge]
      | cons x l =>
        simp only [line,steps_cons,edge]
        split <;> omega

/-- A debt is 1 precisely after the doubled site through the next target.
The last-site convention has debt equal to extra. -/
def Ledger (m q : ℕ → ℕ) : Prop :=
  ∀ j, q j ≤ 1 ∧ (hit T j = true → q j = extra T j) ∧
    (hit T j = false → q j ≤ q (j+1)) ∧
    m j + mark T j + q j = 1 + q (j+1)

theorem ledger : Ledger T (mult T) (extra T) :=
  fun j => ⟨extra_le T j,fun _ => rfl,fun hj => by simp [extra,hj],balance T j⟩

theorem local_counts {m q : ℕ → ℕ} (h : Ledger T m q) (a n : ℕ) :
    |((n:ℤ) - (tally m a n:ℤ)) - (line (arc T a n):ℤ)| ≤ 1 ∧
    0 ≤ (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ∧
    (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ≤ 1 := by
  have hb : tally m a n + tally (mark T) a n + q a = n + q (a+n) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [tally_end,tally_end,← Nat.add_assoc a n 1]
      have := (h (a+n)).2.2.2
      omega
  have ha := arc_marks T a n
  have := (h (a+n)).1
  rw [abs_le]
  have hq : tally (mark T) a n + q a ≤ line (arc T a n) + 1 := by
    clear ha hb this
    induction n generalizing a with
    | zero => simpa [tally,arc_nil,line,steps_nil,edge] using (h a).1
    | succ n ih =>
      cases he : hit T a with
      | true =>
        rw [(h a).2.1 he]
        exact (arc_marks T a (n+1)).2
      | false =>
        rw [tally_tail,arc_cons,show mark T a = 0 by simp [mark,he]]
        simp only [he,Bool.false_eq_true,ite_false,zero_add]
        exact (Nat.add_le_add_left ((h a).2.2.1 he) _).trans (ih (a+1))
  omega

theorem lemma_4_3 (a n : ℕ) :
    |(∑ j ∈ range n, (1 - (mult T (a+j):ℤ))) - (line (arc T a n):ℤ)| ≤ 1 ∧
    0 ≤ (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ∧
    (tally (mark T) a n:ℤ) - (line (arc T a n):ℤ) ≤ 1 := by
  simpa [sum_sub_distrib,tally] using local_counts T (ledger T) a n

end Mimics.Scalar
