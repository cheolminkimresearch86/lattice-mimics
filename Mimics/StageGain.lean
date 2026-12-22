module

public import Mimics.StrictShape
public import Mimics.GuardEnvelope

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

def order (t : ℕ) := t^15
def slope (t : ℕ) := 1 / (4*(t:ℝ)^4)
def gapLog (t : ℕ) := 162*tol t*log ((2*radius t:ℕ):ℝ)
def ratio (t : ℕ) := (radius t:ℝ)/length t
def powerIn (t : ℕ) := exp ((t:ℝ)^11/2)

theorem len_pos (ht : 1 ≤ t) : 0 < (length t:ℝ) := by
  have : 0 < t := ht
  unfold length;positivity

theorem guard_pos (ht : 1 ≤ t) : length t < radius t :=
  Nat.lt_add_of_pos_right (pow_pos ht _)

theorem ratio_eq (ht : 1 ≤ t) : 1 + 16*slope t^2 = ratio t := by
  have : 0 < t := ht
  rw [slope,ratio,radius,length,guard]
  push_cast
  field_simp
  ring

theorem ratio_ge (ht : 1 ≤ t) : 1 ≤ ratio t := by rw [←ratio_eq ht];nlinarith [sq_nonneg (slope t)]

theorem stage_low (ht : 1 ≤ t) (hx : |x| ≤ 1) :
    powerIn t*gain (order t)/8 ≤ amp (order t) (ratio t) x := by
  have hp : 0 < t := ht
  have hx' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hs : 0 < slope t := by unfold slope;positivity
  have hu : slope t ≤ 1/2 := by
    rw [slope,div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hx' (n:=4)]
  have he : (t:ℝ)^11/2 = 2*((order t:ℝ)*slope t) := by
    rw [slope,order,Nat.cast_pow]
    field_simp
    ring
  rw [powerIn,he]
  exact amp_low hx hs hu (ratio_eq ht).le _

theorem log_rad (ht : 1 ≤ t) : log ((2*radius t:ℕ):ℝ) ≤ 20*t := by
  have hp : 0 < radius t := (Nat.zero_le _).trans_lt (guard_pos ht)
  have hh : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu := log_le_log (by positivity : (0:ℝ)<((2*radius t:ℕ):ℝ)) (radius_cast t)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hu
  norm_num at hu ⊢
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<t by linarith),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem log_dom (ht : 110000 ≤ t) :
    log 512 + 40*log (length t) + gapLog t ≤ (t:ℝ)^11/2 := by
  have hh : (110000:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (1:ℝ) ≤ t := by linarith
  have hu := mul_le_mul_of_nonneg_left (log_rad (by omega : 1 ≤ t))
    (show 0 ≤ 162*(16*(t:ℝ)^9) by positivity)
  have hl : (t:ℝ) ≤ (t:ℝ)^10 := le_self_pow₀ hp (by decide)
  have hv := mul_le_mul_of_nonneg_right hh (show 0 ≤ (t:ℝ)^10 by positivity)
  rw [length,Nat.cast_pow,log_pow,gapLog,tol]
  norm_num at hu ⊢
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512),log_le_sub_one_of_pos (show (0:ℝ)<t by linarith)]

theorem stage_dom (ht : 110000 ≤ t) :
    512*(length t:ℝ)^40 * exp (gapLog t) ≤ powerIn t := by
  have hl := len_pos (show 1 ≤ t by omega)
  rw [powerIn,←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_exp]
  norm_num
  exact log_dom ht

end Mimics.Pattern
