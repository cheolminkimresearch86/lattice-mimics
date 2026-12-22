module

public import Mimics.CycleSeries
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Real
namespace Mimics.Scalar


variable {M : ℕ}

/-- Half-integral frequency units. The b-th ordinary character is tone M (2*b). -/
def tone (M : ℕ) (q : ℤ) (j : ℕ) := wave ((q : ℝ) * angle M j)

def factor (M : ℕ) (z x : ℝ) := sin (angle M (x-z))

def mask (M : ℕ) (Z : List ℝ) (x : ℝ) :=
  (Z.map fun z => factor M z x).prod

theorem mask_nil (M : ℕ) (x : ℝ) : mask M [] x = 1 := rfl

theorem mask_cons (M : ℕ) (Z : List ℝ) (z x : ℝ) :
    mask M (z::Z) x = factor M z x * mask M Z x := rfl

theorem tone_add (M : ℕ) (p q : ℤ) (j : ℕ) :
    tone M (p+q) j = tone M p j * tone M q j := by
  simp only [tone,Int.cast_add,add_mul,wave_add]

theorem tone_top (hm : 0 < M) (j : ℕ) :
    tone M M j = ((-1:ℝ)^j : ℂ) := by
  have hp : (M : ℝ) ≠ 0 := by positivity
  have he : wave π = -1 := by simp [wave,Complex.exp_pi_mul_I]
  rw [tone,Int.cast_natCast,angle,
    show (M:ℝ) * (π*j/M) = (j:ℝ)*π by field_simp,← wave_pow,he]
  norm_num

theorem ordinary_cancel (b : ℤ) (hb : 0 < b) (hu : b < M) :
    ∑ j : Fin M, tone M (2*b) j.val = 0 := by
  have bd : |(b:ℝ)| < (M:ℝ) := by
    rw [abs_of_pos (by exact_mod_cast hb)]
    exact_mod_cast hu
  rw [← series_cancel b bd hb.ne',series]
  apply sum_congr rfl
  intro j _
  unfold tone angle
  push_cast
  congr 1
  ring

theorem tone_diff (M : ℕ) (q : ℤ) (j : ℕ) (z : ℝ) :
    2 * Complex.I * (factor M z j:ℂ) * tone M q j =
      wave (-angle M z) * tone M (q+1) j - wave (angle M z) * tone M (q-1) j := by
  have hw (x : ℝ) : 2 * Complex.I * (sin x:ℂ) = wave x - wave (-x) := by
    simp only [wave,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [factor,hw,sub_mul,tone,tone,tone,← wave_add,← wave_add,← wave_add,← wave_add]
  unfold angle
  push_cast
  congr 2 <;> ring

/-- Pair against all modes in the parity class of the remaining number of factors. -/
theorem annihilate (W : Fin M → ℂ) (Z : List ℝ) (q : ℤ)
    (h : ∀ k : ℤ, -(Z.length:ℤ) ≤ k → k ≤ Z.length → (k-Z.length)%2 = 0 →
      ∑ j : Fin M, W j * tone M (q+k) j.val = 0) :
    ∑ j : Fin M, W j * (mask M Z j.val:ℂ) * tone M q j.val = 0 := by
  induction Z generalizing q with
  | nil => simpa [mask_nil] using h 0 (by simp) (by simp) (by simp)
  | cons z l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h
    have hp := ih (q+1) (fun k hk hu he => by
      rw [add_assoc]
      exact h _ (by omega) (by omega) (by omega))
    have hn := ih (q-1) (fun k hk hu he => by
      rw [sub_eq_add_neg,add_assoc]
      exact h _ (by omega) (by omega) (by omega))
    apply mul_left_cancel₀ (show (2:ℂ) * Complex.I ≠ 0 from mul_ne_zero two_ne_zero Complex.I_ne_zero)
    calc
      _ = wave (-angle M z) * (∑ j : Fin M, W j * (mask M l j.val:ℂ) * tone M (q+1) j.val) -
          wave (angle M z) * (∑ j : Fin M, W j * (mask M l j.val:ℂ) * tone M (q-1) j.val) := by
        rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [mask_cons,Complex.ofReal_mul]
        linear_combination W i * (mask M l i.val:ℂ) * tone_diff M q i.val z
      _ = _ := by rw [hp,hn,mul_zero,mul_zero,mul_zero,sub_zero]

end Mimics.Scalar
