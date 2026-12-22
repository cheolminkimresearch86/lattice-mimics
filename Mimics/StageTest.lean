module

public import Mimics.PowerTail

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {μ : ProbabilityMeasure Deck}
variable {N k n r : ℕ} {I S W : Finset ℤ}

open Parity Scalar
variable {M R m : ℕ} {X : Counts} {u b : ℝ}
open Real Mimics.Cycle
open Quad (block block_turn block_add forward sn)
variable {E : ℝ} {T : Finset (Fin M)} {z : ℕ → ℕ}
variable {t : ℕ} {x y : ℝ} {i j : ℤ}

def separator (t : ℕ) (S : Finset ℤ) (x : ℝ) := shape (radius t) S x * boost t x

theorem on_core (ht : 1 ≤ t) (hi : i ∈ win (length t)) : |i| < (radius t:ℤ) :=
  (abs_le.mpr (mem_win.mp hi)).trans_lt (by exact_mod_cast guard_pos ht)

theorem separator_nn (ht : 1 ≤ t) (S : Finset ℤ) (i : ℤ) : 0 ≤ separator t S i :=
  mul_nonneg (shape_nn ((Nat.zero_le _).trans_lt (guard_pos ht)) _ _) (amp_nn _ _ _)

theorem separator_pos (ht : 1 ≤ t) (h : S ⊆ win (length t)) (hi : i ∈ S) :
    0 < separator t S i :=
  mul_pos (shape_pos (on_core ht (h hi)) hi) (boost_pos ht (h hi))

theorem separator_zero (hi : |i| < (radius t:ℤ)) (hx : i ∉ S) :
    separator t S i = 0 := by rw [separator,shape_zero hi hx,zero_mul]

theorem separator_tail (ht : 110000 ≤ t) (hs : S ∈ targets P t) (hj : j ∉ win (length t))
    (hi : i ∈ S) : separator t S j ≤ envelope (length t) j * separator t S i := by
  obtain ⟨h,hz⟩ := typical_iff.mp hs
  have hp : 1 ≤ t := by omega
  rcases lt_or_ge |j| (radius t:ℤ) with hl|hl
  · rw [separator_zero hl (fun h' => hj (h h'))]
    have h0 := separator_nn hp S i
    unfold envelope
    positivity
  have hu := shape_le (on_core hp (h hi)) hi hz j
  have hi' := (shape_pos (on_core hp (h hi)) hi).le
  calc
    _ ≤ exp (gapLog t) * shape (radius t) S i * boost t j :=
      mul_le_mul_of_nonneg_right hu (amp_nn _ _ _)
    _ = (exp (gapLog t)*boost t j) * shape (radius t) S i := by ring
    _ ≤ (envelope (length t) j*boost t i) * shape (radius t) S i :=
      mul_le_mul_of_nonneg_right (stage_tail ht hl (h hi)) hi'
    _ = _ := by unfold separator;ring

end Mimics.Pattern
