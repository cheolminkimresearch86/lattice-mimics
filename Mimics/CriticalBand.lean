module

public import Mimics.LocalWindow

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

variable {g : ℝ → ℝ} {a' b' m' : ℝ} {Z Y : List ℝ}

open Scalar Pattern
variable {M L r : ℕ} {i : ℤ}

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

def localRadius (N M : ℕ) : ℝ := 1/(100*(M:ℝ)) + (N:ℝ)^2/M

theorem local_width (ha : 0 < a) (hM : 0 < M) (N : ℕ) :
    SpanR (localRadius N M/a) (fun x => localWindow N (x/a/M)) := by
  have hh := power_width (show 0 < 1/(2*a*M) by positivity)
    (show 0 < 1/(100*a*M) by positivity) (N^2)
  rw [show localRadius N M/a = 1/(100*a*M)+2*((N^2:ℕ):ℝ)*(1/(2*a*M)) by
    unfold localRadius;push_cast;field_simp]
  unfold SpanR
  refine Eq.mp (congrArg (Hole.Width _) ?_) hh
  funext x
  simp only [localWindow]
  rw [show 2*(1/(2*a*M))*x=x/a/(M:ℝ) by field_simp,
    show 1/(100*a*M)*x=x/a/(M:ℝ)/100 by field_simp]

def testSeq (N M : ℕ) (Z : List ℝ) (i : ℤ) :=
  mask M Z i * localWindow N (i/M)

theorem local_band (ha : 0 < a) (heq : (1-ρ)/2 = a*B) (hN : (16:ℝ) ≤ N)
    (he : M=N^7) (hc : |(Z.length:ℝ)-density N ρ * M| ≤ 5) :
    BandSeq a 0 B (testSeq N M Z) := by
  have hM : 0 < M := by rw [he];exact pow_pos (Nat.cast_pos (α:=ℝ) |>.mp (by linarith)) _
  have hw := (local_width ha hM N).list ha hM Z 0
  have ht := round_width hN he hc
  rw [heq] at ht
  apply trace_width hw _ ((div_lt_iff₀ ha).mpr (by unfold localRadius;linarith))
  intro i
  dsimp
  rw [site,add_zero,add_zero,mul_div_cancel_left₀ _ ha.ne']
  rfl

end Mimics.Endpoint
