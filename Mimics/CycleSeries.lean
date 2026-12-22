module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section
/-! Elementary exponential sums, including the exceptional periodic diagonal. -/
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace Mimics.Cycle

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem wave_ne (x : ℝ) : wave x ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_neg (x : ℝ) : wave (-x) = (wave x)⁻¹ := by simp [wave, Complex.exp_neg]

theorem wave_sub (x y : ℝ) : wave (x - y) = wave x / wave y := by
  rw [sub_eq_add_neg, wave_add, wave_neg, div_eq_mul_inv]

@[simp] theorem conj_wave (x : ℝ) : conj (wave x) = wave (-x) := by
  rw [wave, ← Complex.exp_conj]
  simp [wave]

theorem wave_pow (x : ℝ) (k : ℕ) : wave x ^ k = wave (k * x) := by
  simp [wave, ← Complex.exp_nat_mul, mul_assoc]

theorem wave_period (k : ℤ) : wave (2 * (k * π)) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨k, ?_⟩
  push_cast
  ring

theorem wave_diff (x : ℝ) :
    wave (2 * x) - 1 = wave x * (2 * Complex.I) * (sin x : ℂ) := by
  have h : wave x - wave (-x) = 2 * Complex.I * (sin x : ℂ) := by
    simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [two_mul, wave_add, mul_assoc, ← h, mul_sub, ← wave_add x (-x), add_neg_cancel, wave_zero]

def series (L : ℕ) (x : ℝ) : ℂ := ∑ k : Fin L, wave (k.val * (2 * x))

theorem series_cycle (L : ℕ) (k : ℤ) : series L (k * π) = L := by
  simp only [series, ← wave_pow, wave_period, one_pow, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem series_zero (L : ℕ) : series L 0 = L := by simpa using series_cycle L 0

theorem series_sine (L : ℕ) {x : ℝ} (hx : sin x ≠ 0) :
    series L x = wave (L * x - x) * ((sin (L * x) / sin x : ℝ) : ℂ) := by
  have h : wave (2 * x) ≠ 1 := sub_ne_zero.mp (by
    rw [wave_diff]
    exact mul_ne_zero (mul_ne_zero (wave_ne _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      (Complex.ofReal_ne_zero.mpr hx))
  unfold series
  simp only [← wave_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => wave (2 * x) ^ k), geom_sum_eq h,
    wave_pow, show (L : ℝ) * (2 * x) = 2 * (L * x) by ring, wave_diff, wave_diff,
    wave_sub, Complex.ofReal_div]
  have hi := Complex.I_ne_zero
  have ho := Complex.ofReal_ne_zero.mpr hx
  have hw := wave_ne x
  field_simp

def angle (M : ℕ) (d : ℝ) : ℝ := π * d / M

theorem angle_small {d : ℝ} {M : ℕ} (hd : |d| < (M : ℝ)) : |angle M d| < π := by
  have hm : 0 < (M : ℝ) := (abs_nonneg d).trans_lt hd
  rw [angle, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hm, div_lt_iff₀ hm]
  exact mul_lt_mul_of_pos_left hd pi_pos

theorem sin_angle_ne {d : ℝ} {M : ℕ} (hd : |d| < (M : ℝ)) (hn : d ≠ 0) :
    sin (angle M d) ≠ 0 := by
  have hm : 0 < (M : ℝ) := (abs_nonneg d).trans_lt hd
  have hx : angle M d ≠ 0 := div_ne_zero (mul_ne_zero pi_pos.ne' hn) hm.ne'
  have hs := Real.sinc_pos (angle_small hd)
  rw [sinc_of_ne_zero hx] at hs
  exact fun h => by simp [h] at hs

theorem series_cancel {M : ℕ} (d : ℤ) (hd : |(d : ℝ)| < (M : ℝ)) (hn : d ≠ 0) :
    series M (angle M d) = 0 := by
  have hm : 0 < (M : ℝ) := (abs_nonneg _).trans_lt hd
  have hz : (M : ℝ) * angle M d = d * π := by unfold angle; field_simp
  rw [series_sine M (sin_angle_ne hd (by exact_mod_cast hn)), hz, Real.sin_int_mul_pi]
  simp

end Mimics.Cycle
