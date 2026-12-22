module

public import Mimics.Word
public import Mimics.CycleSeries

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar

variable {M : ℕ} (T : Finset (Fin M))

/-- Read the cycle on its nonnegative integer lift. -/
def hit (j : ℕ) : Bool :=
  if h : j % M < M then decide (⟨j % M,h⟩ ∈ T) else false

theorem hit_lt {j : ℕ} (hj : j < M) :
    hit T j = decide (⟨j,hj⟩ ∈ T) := by
  simp [hit,Nat.mod_eq_of_lt hj,hj]

theorem hit_fin (i : Fin M) : hit T i.val = true ↔ i ∈ T := by
  rw [hit_lt T i.isLt, decide_eq_true_eq]

theorem hit_period (j : ℕ) : hit T (j+M) = hit T j := by
  simp [hit,Nat.add_mod_right]

theorem color_period (he : M%2 = 0) (j : ℕ) : color (j+M) = color j := by
  simp [color,Nat.odd_iff,Nat.add_mod j M 2,he]

/-- A specified starting point is retained even for a full turn. -/
def arc (a n : ℕ) := (((List.range n).map (a + ·)).filter (hit T)).map color

theorem arc_nil (a : ℕ) : arc T a 0 = [] := rfl

theorem arc_cons (a n : ℕ) :
    arc T a (n+1) = if hit T a then color a :: arc T (a+1) n else arc T (a+1) n := by
  have ha : (a + ·) ∘ Nat.succ = (a+1 + ·) := by
    funext i
    change a + (i+1) = _
    omega
  simp only [arc,List.range_succ_eq_map,List.map_cons,List.map_map,ha,Nat.add_zero,
    List.filter_cons]
  split <;> rfl

theorem arc_turn : arc T 0 M = read M T := by
  unfold arc Parity.read Parity.word
  rw [show (fun x : ℕ => 0 + x) = id from funext Nat.zero_add,List.map_id]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [hit_lt T (List.mem_range.mp hj),dite_eq_left (List.mem_range.mp hj)]

/-- Last observed color, with a default for the empty list. -/
def last (b : Bool) (l : List Bool) := l.foldl (fun _ x => x) b

theorem last_cons (b x : Bool) (l : List Bool) : last b (x::l) = last x l := rfl

theorem last_close (b : Bool) (l : List Bool) : last (last b l) l = last b l := by
  cases l <;> rfl

theorem close_steps (b : Bool) (l : List Bool) :
    steps (some (last b l)) none l = circuit l := by
  have tail (c x : Bool) (w : List Bool) :
      steps (some x) (some c) w =
        steps (some x) none w + edge (some (last x w)) (some c) := by
    induction w generalizing x with
    | nil => cases x <;> cases c <;> rfl
    | cons y w ih => rw [steps_cons,steps_cons,last_cons,ih,add_assoc]
  cases l with
  | nil => rfl
  | cons x w => rw [circuit,steps_cons,last_cons,tail,add_comm]

def prev : ℕ → Bool :=
  Nat.rec (last false (Parity.read M T)) (fun j b => if hit T j then color j else b)

theorem prev_zero : prev T 0 = last false (Parity.read M T) := rfl

theorem prev_step (j : ℕ) : prev T (j+1) = if hit T j then color j else prev T j := rfl

theorem prev_walk (a n : ℕ) : prev T (a+n) = last (prev T a) (arc T a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show a+n.succ = a+1+n by omega,ih,arc_cons,prev_step]
    split <;> rfl

theorem prev_period (he : M%2 = 0) (j : ℕ) : prev T (j+M) = prev T j := by
  induction j with
  | zero => rw [prev_walk,arc_turn,prev_zero,last_close]
  | succ j ih =>
    rw [Nat.succ_add,prev_step,prev_step,hit_period,color_period he,ih]

end Mimics.Scalar
