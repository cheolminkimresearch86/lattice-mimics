module

public import Mimics.ScalarTests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Finset Mimics.Parity Mimics.Cycle Real
namespace Mimics.Scalar


variable {M D : ℕ} {w v : Fin M → ℝ}

def loss (i j : Fin M) : ℝ :=
  1 - cos ((2*π/M) * ((j.val:ℝ)-i.val))

theorem loss_bounds (i j : Fin M) : 0 ≤ loss i j ∧ loss i j ≤ 2 := by
  unfold loss
  exact ⟨sub_nonneg.mpr (cos_le_one _),by linarith [neg_one_le_cos ((2*π/M)*((j.val:ℝ)-i.val))]⟩

theorem loss_self (i : Fin M) : loss i i = 0 := by simp [loss]

theorem cosine_floor (hm : 2 ≤ M) :
    8/(M:ℝ)^2 ≤ 1 - cos (2*π/M) := by
  have h : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  have hb : |2*π/(M:ℝ)| ≤ π := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_left h pi_pos.le
  have ht := cos_le_one_sub_mul_cos_sq hb
  have he : 2/π^2 * (2*π/(M:ℝ))^2 = 8/(M:ℝ)^2 := by
    have := pi_pos
    field_simp
    ring
  linarith

theorem cosine_between {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) (hu : x ≤ 2*π-t) :
    cos x ≤ cos t := by
  rcases le_total x π with h|h
  · exact cos_le_cos_of_nonneg_of_le_pi ht h hx
  · rw [← cos_two_pi_sub x]
    exact cos_le_cos_of_nonneg_of_le_pi ht (by linarith) (by linarith)

theorem loss_floor {i j : Fin M} (hne : j ≠ i) : 1 - cos (2*π/M) ≤ loss i j := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd := Fin.val_ne_of_ne hne
  have h1 : 1 ≤ |(j.val:ℝ)-i.val| := by
    have hh : 1 ≤ |(j.val:ℤ)-i.val| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast hh
  have h2 : |(j.val:ℝ)-i.val| + 1 ≤ (M:ℝ) := by
    have hh : |(j.val:ℤ)-i.val| + 1 ≤ (M:ℤ) := by rw [abs_eq_max_neg]; omega
    exact_mod_cast hh
  have ht : 0 < 2*π/(M:ℝ) := by positivity
  apply sub_le_sub_left
  rw [← Real.cos_abs,abs_mul,abs_of_pos ht]
  apply cosine_between ht.le
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 ht.le
  · have hi := mul_le_mul_of_nonneg_left h2 ht.le
    rw [mul_add,mul_one,div_mul_cancel₀ _ hp.ne'] at hi
    linarith

theorem loss_pair (w : Fin M → ℝ) (i : Fin M) :
    ∑ j, w j * loss i j =
      (sums w 0 - sums w 1 * wave (-(2*angle M i.val))).re := by
  rw [sums,sums,sum_mul,← sum_sub_distrib,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [tone,mul_zero,Int.cast_zero,zero_mul,wave_zero,mul_one,Int.cast_ofNat,
    mul_assoc,← wave_add]
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    wave,Complex.exp_ofReal_mul_I_re]
  have he : 2 * angle M j.val + -(2 * angle M i.val) = (2*π/M) * ((j.val:ℝ)-i.val) := by
    unfold angle
    ring
  rw [he,loss]
  ring

theorem loss_match (h : Match D w v) (hd : 1 ≤ D) (i : Fin M) :
    ∑ j, v j * loss i j = ∑ j, w j * loss i j := by
  rw [loss_pair,loss_pair,h 0 (by simp),h 1 (by rw [abs_one];omega)]

end Mimics.Scalar
