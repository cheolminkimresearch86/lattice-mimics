module

public import Mimics.StageTest
public import Mimics.LensWidth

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

variable {g : ℝ → ℝ} {d : ℝ}

theorem SpanR.root_mul (hg : SpanR d g) (hb : 0 < b) (y : ℝ) :
    SpanR (d+b/2) (fun x => Hole.root b y x * g x) := by
  unfold SpanR
  simp only [Complex.ofReal_mul]
  simpa only [mul_comm] using Hole.Width.factor hb hg y

theorem SpanR.list (hg : SpanR (d/a) g) (ha : 0 < a) (hm : 0 < M)
    (Z : List ℝ) (R : ℝ) :
    SpanR ((d + Z.length/(2*(M:ℝ)))/a) (fun x => mask M Z (x/a+R) * g x) := by
  induction Z with
  | nil => simpa only [List.length_nil,Nat.cast_zero,zero_div,add_zero,mask_nil,one_mul] using hg
  | cons z Z ih =>
    have hf := ih.root_mul (by positivity : 0 < 1/(a*M)) (a*(z-R))
    rw [show (d+ ((z::Z).length:ℝ)/(2*M))/a =
        (d+Z.length/(2*(M:ℝ)))/a + 1/(a*M)/2 by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one];field_simp;ring]
    refine Eq.mp (congrArg (SpanR _) ?_) hf
    funext x
    have he : Hole.root (1/(a*M)) (a*(z-R)) x = Scalar.factor M z (x/a+R) := by
      rw [Hole.root,Scalar.factor,angle]
      congr 1
      field_simp
      ring
    rw [he,mask_cons,mul_assoc]

theorem SpanR.shaped (hg : SpanR (d/a) g) (ha : 0 < a) (hr : 0 < R) (S : Finset ℤ) :
    SpanR ((d + (low (strip R (2*R) S)).length/(2*((2*R:ℕ):ℝ)))/a)
      (fun x => shape R S (x/a) * g x) := by
  let T := strip R (2*R) S
  have hh := (hg.list ha (show 0 < 2*R by omega) (low T) R).scale (signLow T)
  simpa only [shape,signed,T,mul_assoc] using hh

end Mimics.Pattern
