module

public import Mimics.CycleCount

@[expose] public section
namespace Mimics.Parity

theorem compare {cost : List Bool → ℕ}
    (ins : ∀ (x : Bool) (u v : List Bool),
      cost (u ++ v) ≤ cost (u ++ x::v) ∧ cost (u ++ x::v) ≤ cost (u ++ v) + 2)
    {l r : List Bool} (h : l.Sublist r) (u : List Bool) :
    cost (u ++ l) ≤ cost (u ++ r) ∧
      cost (u ++ r) ≤ cost (u ++ l) + 2 * (r.length - l.length) := by
  induction h generalizing u with
  | slnil => simp
  | @cons l r x h ih =>
    have hx := ins x u r
    have hi := ih u
    have := h.length_le
    simp only [List.length_cons]
    omega
  | @cons_cons l r x h ih =>
    simpa only [List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_sub_add_right] using ih (u ++ [x])

theorem sublist_line {l r : List Bool} (h : l.Sublist r) :
    line l ≤ line r ∧ line r ≤ line l + 2 * (r.length - l.length) :=
  compare insert_line h []

theorem sublist_cycle {l r : List Bool} (h : l.Sublist r) :
    circuit l ≤ circuit r ∧ circuit r ≤ circuit l + 2 * (r.length - l.length) := by
  refine compare (cost := circuit) ?_ h []
  intro x u v
  have := insert_circuit x u v
  omega

theorem closing_cost (x : Bool) (l : List Bool) :
    line (x::l) ≤ circuit (x::l) ∧ circuit (x::l) ≤ line (x::l) + 1 := by
  have h (a b : Bool) (l : List Bool) :
      steps (some a) none l ≤ steps (some a) (some b) l ∧
      steps (some a) (some b) l ≤ steps (some a) none l + 1 := by
    induction l generalizing a with
    | nil => cases a <;> cases b <;> decide
    | cons c l ih =>
      have := ih c
      simp only [steps_cons]
      omega
  simpa [line,circuit,steps_cons,edge] using h x x l

end Mimics.Parity
