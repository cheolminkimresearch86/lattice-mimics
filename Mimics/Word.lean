module

public import Mimics.Deletion
public import Mimics.Threshold
public import Mimics.SampleOrder

@[expose] public section
namespace Mimics.Parity

open Mimics.Cover Mimics.Gaps

def color (j : ℕ) : Bool := decide (Odd j)

def word (n : ℕ) (x : ℕ → Bool) : List Bool :=
  ((List.range n).filter x).map color

def bits (N : Counts) (i : ℕ) := decide (N i = 1)

def configWord (N : Counts) (n : ℕ) := word n (bits N)

def read (n : ℕ) (T : Finset (Fin n)) : List Bool :=
  word n (fun i => if h : i < n then decide (⟨i,h⟩ ∈ T) else false)

theorem filter_mono {p q : ℕ → Bool} (hp : ∀ i, p i = true → q i = true)
    (l : List ℕ) : (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h,List.filter_cons_of_pos (hp a h)]
      exact .cons_cons a ih
    · rw [List.filter_cons_of_neg h]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq]
        exact .cons a ih
      · rw [List.filter_cons_of_neg hq]
        exact ih

theorem read_mono {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) :
    (read n S).Sublist (read n T) := by
  apply List.Sublist.map
  apply filter_mono
  intro i hi
  by_cases he : i < n
  · simp only [he,dite_eq_left,decide_eq_true_eq] at *
    exact h hi
  · simp [he] at hi

theorem read_eq (n : ℕ) (N : Counts) : read n (observe (sites n) N) = configWord N n := by
  unfold read configWord word
  congr 1
  apply List.filter_congr
  intro i hi
  have he := List.mem_range.mp hi
  rw [dite_eq_left he]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,bits,decide_eq_true_eq,observe,readBits,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,Binary.decode,sites]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem color_succ (n : ℕ) : color n.succ = !color n := by
  by_cases h : Odd n <;> simp [color,Nat.odd_add_one,h]

theorem flip_steps (x : Bool) (l : List Bool) :
    steps (some (!x)) none (l.map Bool.not) = steps (some x) none l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,steps_cons,steps_cons,ih]
    cases x <;> cases y <;> rfl

theorem flip_line (l : List Bool) : line (l.map Bool.not) = line l := by
  cases l with
  | nil => rfl
  | cons x l => simp [line,steps_cons,edge,flip_steps]

theorem tail_word (N : Counts) (n : ℕ) :
    configWord N (n+1) =
      if N 0 = 1 then false :: (configWord (shift 1 N) n).map Bool.not
      else (configWord (shift 1 N) n).map Bool.not := by
  have he : bits N ∘ Nat.succ = bits (shift 1 N) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply,bits,bits,decide_eq_true_eq,decide_eq_true_eq]
    simp [shift]
  have hc : color ∘ Nat.succ = Bool.not ∘ color := funext color_succ
  unfold configWord word
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map,he]
  split
  next h =>
    have h0 : N 0 = 1 := by simpa [bits] using h
    simp only [List.map_cons,List.map_map,hc,h0,ite_true]
    rfl
  next h =>
    have h0 : N 0 ≠ 1 := by simpa [bits] using h
    simp [List.map_map,hc,h0]

end Mimics.Parity
