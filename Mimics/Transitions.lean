module

public import Mathlib.Data.List.Basic

@[expose] public section
namespace Mimics.Parity

/-- A missing endpoint contributes no transition. -/
def edge (x y : Option Bool) : ℕ :=
  match x,y with
  | some a, some b => if a = b then 0 else 1
  | _,_ => 0

def steps (x y : Option Bool) (l : List Bool) : ℕ :=
  l.foldr (fun a k t => edge t (some a) + k (some a)) (fun t => edge t y) x

theorem steps_nil (x y : Option Bool) : steps x y [] = edge x y := rfl
theorem steps_cons (x y : Option Bool) (a : Bool) (l : List Bool) :
    steps x y (a::l) = edge x (some a) + steps (some a) y l := rfl

def line := steps none none

def circuit : List Bool → ℕ
  | [] => 0
  | a::l => steps (some a) (some a) l

theorem triangle (a x b : Bool) :
    edge (some a) (some x) + edge (some x) (some b) =
      edge (some a) (some b) ∨
    edge (some a) (some x) + edge (some x) (some b) =
      edge (some a) (some b) + 2 := by
  cases a <;> cases x <;> cases b <;> decide

theorem insert_steps (a b x : Bool) (u v : List Bool) :
    steps (some a) (some b) (u ++ x::v) = steps (some a) (some b) (u ++ v) ∨
    steps (some a) (some b) (u ++ x::v) = steps (some a) (some b) (u ++ v) + 2 := by
  induction u generalizing a with
  | nil =>
    cases v with
    | nil => exact triangle a x b
    | cons c v =>
      have := triangle a x c
      simp only [List.nil_append, steps_cons]
      omega
  | cons c u ih =>
    have := ih c
    simp only [List.cons_append, steps_cons]
    omega

theorem bounded_steps (a b : Option Bool) (x : Bool) (u v : List Bool) :
    steps a b (u ++ v) ≤ steps a b (u ++ x::v) ∧
    steps a b (u ++ x::v) ≤ steps a b (u ++ v) + 2 := by
  have tri (a b : Option Bool) :
      edge a b ≤ edge a (some x) + edge (some x) b ∧
      edge a (some x) + edge (some x) b ≤ edge a b + 2 := by
    cases a with
    | none =>
      cases b with
      | none => simp [edge]
      | some b => cases x <;> cases b <;> decide
    | some a =>
      cases b with
      | none => cases x <;> cases a <;> decide
      | some b => have := triangle a x b; omega
  induction u generalizing a with
  | nil =>
    cases v with
    | nil => exact tri a b
    | cons c v =>
      have := tri a (some c)
      simp only [List.nil_append,steps_cons]
      omega
  | cons c u ih =>
    have := ih (some c)
    simp only [List.cons_append,steps_cons]
    omega

theorem insert_line (x : Bool) (u v : List Bool) :
    line (u ++ v) ≤ line (u ++ x::v) ∧ line (u ++ x::v) ≤ line (u ++ v) + 2 :=
  bounded_steps none none x u v

theorem closing (a b c : Bool) (l : List Bool) :
    steps (some a) (some b) (l ++ [c]) = steps (some a) (some c) l + edge (some c) (some b) := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append,steps_cons,ih,Nat.add_assoc]

theorem rotate (x : Bool) (v : List Bool) : circuit (x::v) = circuit (v ++ [x]) := by
  cases v with
  | nil => rfl
  | cons y v => simp only [circuit,steps_cons,List.cons_append,closing,Nat.add_comm]

theorem insert_circuit (x : Bool) (u v : List Bool) :
    circuit (u ++ x::v) = circuit (u ++ v) ∨
    circuit (u ++ x::v) = circuit (u ++ v) + 2 := by
  cases u with
  | nil =>
    simp only [List.nil_append,rotate x v]
    cases v with
    | nil => left; cases x <;> rfl
    | cons y w => simpa only [List.append_nil, List.cons_append, circuit] using insert_steps y y x w []
  | cons y w => exact insert_steps y y x w v

end Mimics.Parity
