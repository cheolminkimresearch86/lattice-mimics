module

public import Mimics.ClipCost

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

open Mimics.Quad Mimics.Cycle

theorem sinc_integral (x : ℝ) :
    sinc x = ∫ t in (0:ℝ)..1, cos (x*t) := by
  by_cases hx : x=0
  · simp [hx]
  rw [intervalIntegral.integral_comp_mul_left _ hx,integral_cos,sinc_of_ne_zero hx]
  simp [div_eq_mul_inv,mul_comm]

theorem sinc_lip (x y : ℝ) : |sinc x-sinc y| ≤ |x-y| := by
  rw [sinc_integral,sinc_integral,←intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t => cos (x*t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => cos (y*t))).intervalIntegrable _ _)]
  rw [←Real.norm_eq_abs]
  have hh : |x-y| = |x-y| * |(1:ℝ)-0| := by simp
  rw [hh]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le (by norm_num)] at ht
  rw [Real.norm_eq_abs]
  apply (abs_cos_sub_cos_le _ _).trans
  rw [←sub_mul,abs_mul,abs_of_pos ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) ht.2

theorem sinc_half (hx : |x| ≤ π/2) : 1/2 ≤ sinc x := by
  have he : sinc |x| = sinc x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sinc_neg]
  rw [←he]
  rcases (abs_nonneg x).eq_or_lt with hx0|hx0
  · rw [←hx0,sinc_zero];norm_num
  rw [sinc_of_ne_zero hx0.ne',le_div_iff₀ hx0]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four]))
    hx0.le).trans (mul_le_sin hx0.le hx)

theorem chord_identity (hm : 0 < M) (x : ℝ) :
    chord M x = |x| * |sinc (angle M x)| := by
  by_cases hx : x=0
  · simp [hx,chord,sn,angle]
  have hp : angle M x ≠ 0 := div_ne_zero (mul_ne_zero pi_pos.ne' hx) (by positivity)
  rw [chord,sn,sinc_of_ne_zero hp,abs_div,angle,abs_div,abs_mul,abs_of_pos pi_pos,
    abs_of_pos (by positivity : (0:ℝ) < M)]
  field_simp

end Mimics.Endpoint
