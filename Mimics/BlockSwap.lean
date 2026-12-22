module

public import Mimics.BondMixture
public import Mimics.StartScore

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Cuts
set_option maxHeartbeats 800000

open scoped Classical
variable {ι : Type} {M : ℕ}
structure Blocks (ι : Type) (M : ℕ) where
  pos : ι → ℕ
  room : ∀ i, pos i + 4 < M
  sep : ∀ i j, i ≠ j → pos i + 4 < pos j ∨ pos j + 4 < pos i

variable (G : Blocks ι M)
def atB (i : ι) (k : ℕ) : Fin M := ⟨G.pos i+k % 5, by have := G.room i; omega⟩
def left (i : ι) := atB G i 1
def right (i : ι) := atB G i 2
theorem block_eq (i j : ι) (k l : ℕ) :
    atB G i k = atB G j l ↔ i = j ∧ k%5=l%5 := by
  rw [Fin.ext_iff]; unfold atB; dsimp only
  by_cases h : i=j
  · simp [h]
  · have := G.sep i j h; have h1 := Nat.mod_lt k (by decide : 0<5); have h2 := Nat.mod_lt l (by decide : 0<5); simp only [h,false_and,iff_false]; omega

def Eligible (T : Finset (Fin M)) (i : ι) : Prop :=
  atB G i 0 ∈ T ∧ atB G i 3 ∉ T ∧ atB G i 4 ∈ T ∧
  (left G i ∈ T ↔ right G i ∉ T)
def orient (T : Finset (Fin M)) (i : ι) := decide (Eligible G T i ∧ left G i ∈ T)
def Canon (T : Finset (Fin M)) := ∀ i, Eligible G T i → left G i ∉ T
def Live (T : Finset (Fin M)) (x : ι → Bool) := ∀ i, x i = true → Eligible G T i

def Tog (x : ι → Bool) (k : Fin M) := ∃ i, x i = true ∧ (k = left G i ∨ k = right G i)
def turn (T : Finset (Fin M)) (x : ι → Bool) :=
  univ.filter fun k => if Tog G x k then k ∉ T else k ∈ T
def cold (T : Finset (Fin M)) := turn G T (orient G T)

variable (T : Finset (Fin M)) (x : ι → Bool)
theorem turn_at (k : Fin M) :
    k ∈ turn G T x ↔ if Tog G x k then k ∉ T else k ∈ T := by simp [turn]
theorem twice : turn G (turn G T x) x = T := by
  ext k; rw [turn_at,turn_at]; split <;> simp
theorem tog_at (i : ι) (k : ℕ) :
    Tog G x (atB G i k) ↔ x i = true ∧ (k%5 = 1 ∨ k%5 = 2) := by
  simp only [Tog,left,right,block_eq,show 1%5=1 by decide,show 2%5=2 by decide]
  grind
theorem left_at (i : ι) :
    left G i ∈ turn G T x ↔ if x i then left G i ∉ T else left G i ∈ T := by
  simp [turn_at,left,tog_at]
theorem right_at (i : ι) :
    right G i ∈ turn G T x ↔ if x i then right G i ∉ T else right G i ∈ T := by
  simp [turn_at,right,tog_at]
theorem eligible_turn (i : ι) : Eligible G (turn G T x) i ↔ Eligible G T i := by
  simp only [Eligible,left,right,turn_at,tog_at]
  cases h : x i <;> norm_num; tauto

theorem cold_canon : Canon G (cold G T) := by
  intro i
  rw [cold,eligible_turn,left_at]; simp [orient]; split_ifs <;> tauto
theorem live_cold : Live G (cold G T) (orient G T) := by
  intro i; simp [cold,eligible_turn,orient]; tauto
theorem warm (hc : Canon G T) (hx : Live G T x) :
    orient G (turn G T x) = x ∧ cold G (turn G T x) = T := by
  have he : orient G (turn G T x) = x := by
    funext i
    simp only [orient,eligible_turn,left_at]
    cases hi : x i
    · simp; exact hc i
    · simp [hx i hi,hc i (hx i hi)]
  rw [cold,he,twice]; simp

variable [Fintype ι]
theorem turn_sum (hc : Canon G T) (hx : Live G T x) (f : Fin M → ℝ) :
    ∑ k ∈ turn G T x, f k = (∑ k ∈ T, f k) +
      ∑ i, bit (x i) * (f (left G i) - f (right G i)) := by
  let d := fun (i : ι) (k : Fin M) =>
    bit (x i) * ((if k=left G i then f k else 0) - (if k=right G i then f k else 0))
  have eq (k : Fin M) : (if k ∈ turn G T x then f k else 0) =
      (if k ∈ T then f k else 0) + ∑ i, d i k := by
    by_cases h : Tog G x k
    · obtain ⟨i,hi,hk⟩ := h
      have h1 := hc i (hx i hi)
      have h2 : right G i ∈ T := by
        by_contra hn;exact h1 ((hx i hi).2.2.2.mpr hn)
      rw [sum_eq_single i]
      · rcases hk with rfl|rfl <;>
          simp [left_at,right_at,hi,h1,h2,d,bit,show left G i ≠ right G i by
            simp [left,right,block_eq],show right G i ≠ left G i by simp [left,right,block_eq]]
      · intro j _ hj
        rcases hk with rfl|rfl <;> simp [d,left,right,block_eq,Ne.symm hj]
      · simp
    · rw [sum_eq_zero (f:=fun i => d i k)]
      · simp [turn_at,h]
      · intro i _
        by_cases hi : x i = true
        · simp [d,show k ≠ left G i from fun e => h ⟨i,hi,.inl e⟩,
            show k ≠ right G i from fun e => h ⟨i,hi,.inr e⟩]
        · simp [d,bit,hi]
  have he := sum_congr (s₁:=univ) rfl (fun k _ => eq k)
  rw [sum_add_distrib,sum_comm (f:=fun k i => d i k)] at he
  simpa [d,← sum_filter,← mul_sum,sum_sub_distrib] using he

end Mimics.Cuts
