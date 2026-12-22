module

public import Mimics.LocalBand
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
variable {M L t s n D : ℕ} {γ : ℝ}


def gapN (i j : Fin M) := ((i.val:ℤ)-j.val).natAbs
def sep (i j : Fin M) := min (gapN i j) (M-gapN i j)

theorem gap_real (i j : Fin M) : (gapN i j : ℝ) = |(i.val:ℝ)-j.val| := by
  simp [gapN]

theorem gap_lt (i j : Fin M) : gapN i j < M := by unfold gapN; omega

theorem sep_le (i j : Fin M) : 2 * sep i j ≤ M := by unfold sep; omega

theorem sep_pos {i j : Fin M} (h : i ≠ j) : 0 < sep i j := by
  have := gap_lt i j
  unfold sep gapN at *
  omega

theorem abs_sin (j y : Fin M) :
    |sin (angle M ((j.val:ℝ)-y.val))| = sin (angle M (sep j y)) := by
  have hm : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hi : (gapN j y:ℝ) < M := by exact_mod_cast gap_lt j y
  have ha : |angle M ((j.val:ℝ)-y.val)| = angle M (gapN j y) := by
    rw [angle,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hm,angle,gap_real]
  have hx : angle M (gapN j y) < π := by
    rw [angle,div_lt_iff₀ hm]; exact mul_lt_mul_of_pos_left hi pi_pos
  have hp : 0 ≤ angle M (gapN j y) := by unfold angle; positivity
  have hs := abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp hx.le)
  have hu : |sin (angle M ((j.val:ℝ)-y.val))| = sin (angle M (gapN j y)) := by
    rw [← hs,← ha]
    cases le_total 0 (angle M ((j.val:ℝ)-y.val)) with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h,sin_neg,abs_neg]
  rw [hu,sep]
  cases le_total (gapN j y) (M-gapN j y) with
  | inl h => rw [min_eq_left h]
  | inr h =>
    rw [min_eq_right h,Nat.cast_sub (gap_lt _ _).le,
      show angle M ((M:ℝ)-gapN j y) = π - angle M (gapN j y) by unfold angle;field_simp,
      sin_pi_sub]

theorem chord_floor (j y : Fin M) :
    2*(sep j y:ℝ)/M ≤ |sin (angle M ((j.val:ℝ)-y.val))| := by
  have hm : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hl : 2*(sep j y:ℝ) ≤ M := by exact_mod_cast sep_le j y
  rw [abs_sin]
  have hu : angle M (sep j y) ≤ π / 2 := by
    rw [angle,div_le_iff₀ hm]; nlinarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
  rw [show 2*(sep j y:ℝ)/M = 2/π * angle M (sep j y) by unfold angle;field_simp]
  exact Real.mul_le_sin (by unfold angle; positivity) hu

theorem beam_series (d : ℕ) (y j : Fin M) :
    beam d y j = series (d+1) (angle M ((j.val:ℝ) - y.val)) := by
  refine sum_congr rfl fun i _ => ?_
  rw [mode_nat,mode_nat,node,node,wave_pow,wave_pow,conj_wave,← wave_add]
  unfold angle
  congr 1
  ring

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem taper_diag (d : ℕ) (y : Fin M) : taper d y y = 1 := by
  have hp : (0:ℝ) < d+1 := by positivity
  rw [taper,beam_series,sub_self,show angle M 0 = 0 by simp [angle],series_zero]
  rw [Complex.norm_natCast,Nat.cast_add,Nat.cast_one,div_self (pow_ne_zero 2 hp.ne')]

@[simp] theorem window_diag (γ : ℝ) (n : ℕ) (y : Fin M) : window γ n y y = 1 := by
  simp [window,taper_diag]

theorem taper_le (d : ℕ) (y j : Fin M) : taper d y j ≤ 1 := by
  have h : ‖beam d y j‖ ≤ (d:ℝ)+1 := by
    rw [beam_series,series]
    apply (norm_sum_le _ _).trans
    simp
  rw [taper,div_le_iff₀ (by positivity),one_mul]
  gcongr

theorem taper_small {d : ℕ} {j y : Fin M} (hj : j ≠ y)
    (hd : (M:ℝ)/(sep j y) ≤ (d:ℝ)+1) : taper d y j ≤ 1/4 := by
  have hm : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hr : (0:ℝ) < sep j y := by exact_mod_cast sep_pos hj
  have hh := chord_floor j y
  let x := angle M ((j.val:ℝ)-y.val)
  have hx : 0 < |sin x| := lt_of_lt_of_le (by positivity) hh
  have hn : ‖beam d y j‖ ≤ ((d:ℝ)+1)/2 := by
    rw [beam_series, series_sine _ (abs_pos.mp hx),norm_mul,wave_norm,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_div,div_le_iff₀ hx]
    refine (abs_sin_le_one _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [div_le_iff₀ hr] at hd
    field_simp
    linarith
  rw [taper,div_le_iff₀ (by positivity)]
  nlinarith [sq_le_sq₀ (norm_nonneg (beam d y j)) (by positivity : (0:ℝ) ≤ ((d:ℝ)+1)/2) |>.mpr hn]

end Mimics.Quad
