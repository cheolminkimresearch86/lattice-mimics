module

public import Mimics.Transitions

@[expose] public section
namespace Mimics.Parity

/-- Distance to the next point ranges from zero to d-1 inside a gap d. -/
def starts (d : ℕ) : ℕ := ((List.range d).filter fun j => j % 2 == 1).length

theorem starts_eq (d : ℕ) : starts d = d / 2 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold starts at *
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

def next (x : Bool) (d : ℕ) := if d % 2 = 1 then !x else x

def finish (x : Bool) (l : List ℕ) : Bool := l.foldl next x

def vertices (x : Bool) (l : List ℕ) : List Bool :=
  l.foldr (fun d k t => t :: k (next t d)) (fun _ => []) x

theorem finish_nil (x : Bool) : finish x [] = x := rfl
theorem finish_cons (x : Bool) (d : ℕ) (l : List ℕ) :
    finish x (d::l) = finish (next x d) l := rfl
theorem vertices_nil (x : Bool) : vertices x [] = [] := rfl
theorem vertices_cons (x : Bool) (d : ℕ) (l : List ℕ) :
    vertices x (d::l) = x :: vertices (next x d) l := rfl

def oddSteps (ds : List ℕ) := (ds.map fun d => d % 2).sum

theorem finish_eq (x : Bool) (ds : List ℕ) : finish x ds = next x ds.sum := by
  induction ds generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [finish_cons,ih,List.sum_cons]
    unfold next
    have h (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rw [Nat.add_mod d l.sum 2]
    rcases h d with hd|hd <;> rcases h l.sum with hl|hl <;> simp [hd,hl]

theorem edge_next (x : Bool) (d : ℕ) :
    edge (some x) (some (next x d)) = d % 2 := by
  by_cases h : d % 2 = 1
  · cases x <;> simp [edge,next,h]
  · simp [edge,next,h]
    omega

theorem count_path (x : Bool) (ds : List ℕ) :
    steps (some x) (some (finish x ds)) (vertices x ds) = oddSteps ds := by
  induction ds generalizing x with
  | nil => cases x <;> rfl
  | cons d l ih =>
    have h (x y z : Bool) (l : List ℕ) :
        steps (some x) (some z) (vertices y l) =
          edge (some x) (some y) + steps (some y) (some z) (vertices y l) ∨ l = [] := by
      cases l with
      | nil => exact Or.inr rfl
      | cons e l => left; simp [vertices_cons,steps_cons,edge]
    simp only [vertices_cons, steps_cons,finish_cons, show edge (some x) (some x) = 0 by simp [edge],
      Nat.zero_add]
    rcases h x (next x d) (finish (next x d) l) l with hl | hl
    · rw [hl,edge_next,ih]
      simp [oddSteps]
    · subst l
      simp [vertices_nil,steps_nil,finish_nil,edge_next,oddSteps]

theorem closed_count (x : Bool) (ds : List ℕ) (h : ds.sum % 2 = 0) :
    circuit (vertices x ds) = oddSteps ds := by
  have he : finish x ds = x := by simp [finish_eq,next,h]
  rw [← count_path,he]
  cases ds with
  | nil => cases x <;> rfl
  | cons d ds => simp [vertices_cons,circuit,steps_cons,edge]

theorem gap_accounting (ds : List ℕ) :
    ds.sum = oddSteps ds + 2 * (ds.map starts).sum := by
  induction ds with
  | nil => rfl
  | cons d l ih =>
    simp only [oddSteps,List.sum_cons,List.map_cons,starts_eq] at *
    omega

theorem cycle_identity (x : Bool) (ds : List ℕ) (h : ds.sum % 2 = 0) :
    (ds.map starts).sum = (ds.sum - circuit (vertices x ds))/2 := by
  rw [closed_count x ds h]
  have := gap_accounting ds
  omega

end Mimics.Parity
