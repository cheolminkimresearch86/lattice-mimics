module

public import Mimics.RootRatio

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

def shape (R : ℕ) (S : Finset ℤ) (x : ℝ) := signed (strip R (2*R) S) (x+R)

theorem shape_eval (hR : 0 < R) (S : Finset ℤ) (i : ℤ) :
    shape R S i = signed (strip R (2*R) S) (residue (M:=2*R) (by omega) (i+R)).val := by
  rw [shape,←signed_res (by omega) (by omega),Int.cast_add,Int.cast_natCast]

theorem shape_nn (hR : 0 < R) (S : Finset ℤ) (i : ℤ) : 0 ≤ shape R S i := by
  rw [shape_eval hR];exact signed_nn (by omega) _

theorem strip_iff (h : |i| < (R:ℤ)) (hp : 0 < 2*R) :
    residue hp (i+R) ∈ strip R (2*R) S ↔ i ∈ S := by
  rw [abs_lt] at h
  simp [strip,residue_val,Int.emod_eq_of_lt (show 0 ≤ i+(R:ℤ) by omega)
    (show i+(R:ℤ) < 2*(R:ℤ) by omega)]

theorem shape_pos (h : |i| < (R:ℤ)) (hi : i ∈ S) : 0 < shape R S i := by
  rw [shape_eval (by have := abs_nonneg i;omega)]
  exact low_pos _ (by omega) ((strip_iff h _).mpr hi)

theorem shape_zero (h : |i| < (R:ℤ)) (hi : i ∉ S) : shape R S i = 0 := by
  rw [shape_eval (by have := abs_nonneg i;omega)]
  exact signed_zero (mt (strip_iff h _).mp hi)

theorem shape_le (h : |i| < (R:ℤ)) (hi : i ∈ S)
    (hh : Regular (2*R) (mult (strip R (2*R) S)) b E) (j : ℤ) :
    shape R S j ≤ exp (162*E*log ((2*R:ℕ):ℝ)) * shape R S i := by
  have hR : 0 < R := by have := abs_nonneg i;omega
  rw [shape_eval hR,shape_eval hR]
  exact signed_le (by omega) hh ((strip_iff h _).mpr hi) _

end Mimics.Pattern
