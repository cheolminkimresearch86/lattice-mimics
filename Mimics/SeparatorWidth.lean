module

public import Mimics.RootWidth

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

def over (t : ℕ) := 1/(100*(length t:ℝ)) + (timesD (order t):ℝ)/(2*(length t:ℝ))
def bandCost (t : ℕ) (S : Finset ℤ) := over t +
  (low (strip (radius t) (2*radius t) S)).length / (2*((2*radius t:ℕ):ℝ))

theorem boost_width (ha : 0 < a) (ht : 1 ≤ t) :
    SpanR (over t/a) (fun x => boost t (x/a)) := by
  have hl := len_pos ht
  have hh := power_width (show 0 < 1/(4*a*length t) by positivity)
    (show 0 < 1/(100*a*length t) by positivity) (timesD (order t))
  have hc : SpanR (over t/a) (fun x => taper (order t) (x/(a*length t))) := by
    rw [show over t/a = 1/(100*a*length t)+2*(timesD (order t):ℝ)*(1/(4*a*length t)) by
      unfold over;field_simp;ring]
    unfold SpanR
    refine Eq.mp (congrArg (Hole.Width _) ?_) hh
    funext x
    simp only [taper]
    rw [show 2*(1/(4*a*length t))*x = x/(a*length t)/2 by field_simp;ring,
      show 1/(100*a*length t)*x = x/(a*length t)/100 by field_simp]
  simpa only [boost,amp,div_div] using
    hc.cheb_sq (a*length t) (ratio t) (order t)

theorem separator_width (ha : 0 < a) (ht : 1 ≤ t) (S : Finset ℤ) :
    SpanR (bandCost t S/a) (fun x => separator t S (x/a)) :=
  (boost_width ha ht).shaped ha ((Nat.zero_le _).trans_lt (guard_pos ht)) S

theorem separator_band (ha : 0 < a) (ht : 1 ≤ t) (hu : bandCost t S < a*B) (θ : ℝ) :
    BandSeq a θ B (fun j => separator t S j) := by
  have hw := shift_width (separator_width ha ht S) (-(a*θ))
  apply trace_width hw _ ((div_lt_iff₀ ha).mpr (by linarith))
  intro j
  dsimp
  rw [site,show (a*((j:ℝ)+θ)+ -(a*θ))/a = (j:ℝ) by field_simp;ring]

end Mimics.Pattern
