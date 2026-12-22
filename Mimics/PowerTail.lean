module

public import Mimics.StageGain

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

theorem guard_account {q w g L H A : ℝ} (hq : 0 < q) (hu : q ≤ 2*w) (hw : 0 < w)
    (hg : 0 < g) (hL : 0 < L) (ha : 0 < A) (h : 512*L^40*A ≤ H) :
    A*(g/w^6) ≤ 1/L^40/q^6 * (H*g/8) := by
  have hs : 8*q^6 ≤ 512*w^6 := by
    linarith [pow_le_pow_left₀ hq.le hu 6]
  have hj := mul_le_mul_of_nonneg_right hs (show 0 ≤ L^40*A by positivity)
  have hk := mul_le_mul_of_nonneg_right h (show 0 ≤ w^6 by positivity)
  field_simp
  linarith

def boost (t : ℕ) (x : ℝ) := amp (order t) (ratio t) (x/length t)

theorem size_on (ht : 1 ≤ t) (hi : i ∈ win (length t)) :
    |(i:ℝ)/(length t:ℝ)| ≤ 1 := by
  have h := mem_win.mp hi
  rw [abs_div,abs_of_pos (len_pos ht),div_le_iff₀ (len_pos ht),one_mul]
  exact_mod_cast abs_le.mpr h

theorem boost_pos (ht : 1 ≤ t) (hi : i ∈ win (length t)) : 0 < boost t i :=
  lt_of_lt_of_le (div_pos (mul_pos (exp_pos _) (gain_pos _)) (by norm_num))
    (stage_low ht (size_on ht hi))

theorem stage_tail (ht : 110000 ≤ t) (hj : (radius t:ℤ) ≤ |j|)
    (hi : i ∈ win (length t)) :
    exp (gapLog t)*boost t j ≤ envelope (length t) j * boost t i := by
  have hp : 1 ≤ t := by omega
  have hl := len_pos hp
  have hn : 1 ≤ (length t:ℝ) := by exact_mod_cast (one_le_pow₀ hp (n:=16))
  have hu : ratio t ≤ |(j:ℝ)/length t| := by
    rw [ratio,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) hl.le
  have hx := (ratio_ge hp).trans hu
  have hs : 1 + |(j:ℝ)|/(length t:ℝ)^7 ≤ 2*|(j:ℝ)/length t| := by
    have he := div_le_div_of_nonneg_left (abs_nonneg (j:ℝ)) hl (le_self_pow₀ hn (by decide : 7 ≠ 0))
    rw [abs_div,abs_of_pos hl] at hx ⊢
    linarith
  rw [boost,boost,envelope]
  exact (mul_le_mul_of_nonneg_left (amp_high (ratio_ge hp) hu (order t)) (exp_pos _).le).trans
    ((guard_account (by positivity) hs (by linarith) (gain_pos _) hl (exp_pos _) (stage_dom ht)).trans
      (mul_le_mul_of_nonneg_left (stage_low hp (size_on hp hi)) (by positivity)))

end Mimics.Pattern
