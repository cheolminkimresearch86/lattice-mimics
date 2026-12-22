module

public import Mimics.FactorialL2
public import Work2.SineFourier

@[expose] public section
noncomputable section
namespace Mimics.Alignment
open Finset MeasureTheory Work2.Model Filter Topology
open scoped InnerProductSpace ComplexConjugate

open Work2
variable {r : ℕ}
def shift (x : Coordinates r) (t : ℝ) : Coordinates r := fun i => x i + t

theorem close_bound (x y : Coordinates r) (i j : Fin r) (t u q : ℝ)
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (h2 : q * |x i - y j| ≤ 1) :
    (1 + |t-u|)*q ≤ 2 * (1+‖shift x t‖) * (1+‖shift y u‖) := by
  have hx : |x i+t| ≤ ‖shift x t‖ := norm_le_pi_norm (shift x t) i
  have hy : |y j+u| ≤ ‖shift y u‖ := norm_le_pi_norm (shift y u) j
  have hd : |t-u| ≤ ‖shift x t‖ + ‖shift y u‖ + |x i-y j| := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith [(abs_le.mp (le_refl |x i-y j|)).1,
       (abs_le.mp (le_refl |x i-y j|)).2]
  have hh := mul_le_mul_of_nonneg_right hd h0
  have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (shift x t))
  have h4 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (shift y u))
  linarith [norm_nonneg (shift x t),norm_nonneg (shift y u),
    mul_nonneg (norm_nonneg (shift x t)) (norm_nonneg (shift y u))]

theorem sinc_decay (d : ℝ) : |sineKernel d| * |d| ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_sineKernel_mul_argument_le d)
  rw [abs_mul,abs_of_pos Real.pi_pos]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])

theorem separated (F : SchwartzMap (Coordinates r) ℂ) (x y : Coordinates r)
    (i j : Fin r) (t u q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (h2 : q * |x i - y j| ≤ 1) :
    (1+|t-u|)^2 * q^2 * (‖F (shift x t)‖ * ‖F (shift y u)‖) ≤
      4 * cost F^2 * (radial (shift x t) * radial (shift y u)) := by
  have h := pow_le_pow_left₀ (by positivity) (close_bound x y i j t u q h0 h1 h2) 2
  rw [mul_pow] at h
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  have hx := cost_bound F (shift x t)
  have hy := cost_bound F (shift y u)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)) (by norm_num : (0:ℝ) ≤ 4)
  convert hh using 1 <;> ring

end Mimics.Alignment
