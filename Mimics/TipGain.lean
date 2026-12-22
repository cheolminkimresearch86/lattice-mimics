module

public import Mimics.DriftIntegral
public import Mimics.RayMultiplier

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

def inwardGain (R d u : ℝ) := gain R (R-d) (R-u)

theorem interior_tip (_hx : |x| < R) :
    ∃ side : Bool, x = tip R side (R-|x|) := by
  rcases le_total 0 x with h|h
  · exact ⟨true,by simp [tip,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [tip,abs_of_nonpos h]⟩

theorem inside_tip (hd : 0 < d) (hu : d ≤ R) : |R-d| < R :=
  abs_lt.mpr ⟨by linarith,by linarith⟩

theorem gain_tip (R d u : ℝ) (side : Bool) :
    gain R (tip R side d) (tip R side u) = inwardGain R d u := by
  rw [gain,tip_square,tip_square,tip_distance,inwardGain,gain,
    show R^2-(R-d)^2=d*(2*R-d) by ring,show R^2-(R-u)^2=u*(2*R-u) by ring,
    show R-d-(R-u)=u-d by ring,abs_sub_comm]

theorem tip_formula (hd : 0 ≤ d) (hu : d ≤ R) (u : ℝ) :
    inwardGain R d u =
      arsinh (√d * √(2*R-d) * (√u*√(2*R-u))/(R*|d-u|)) := by
  have hp : 0 ≤ 2*R-d := by linarith
  rw [←gain_tip _ _ _ true,gain,tip_square,tip_square,tip_distance,
    sqrt_mul (mul_nonneg hd hp),sqrt_mul hd]
  by_cases h : 0 ≤ u
  · rw [sqrt_mul h]
  · have hn := le_of_not_ge h
    rw [sqrt_eq_zero_of_nonpos hn,sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hn (by linarith : 0 ≤ 2*R-u)),zero_mul]

theorem arsinh_lower (ha : 0 ≤ a) (hb : a ≤ 1) : a/2 ≤ arsinh a := by
  have hp : 1 ≤ √(1+a^2) := one_le_sqrt.mpr (by nlinarith)
  have hh := one_sub_inv_le_log_of_pos (show 0 < a+1 by positivity)
  apply le_trans _ (Real.log_le_log (show 0 < a+1 by positivity) (add_le_add_right hp a))
  apply le_trans _ hh
  rw [le_sub_comm,←one_div,div_le_iff₀ (by positivity)]
  nlinarith

theorem ring_kernel (hd : 0 < d) (hdR : d ≤ R)
    (hu : 4*d ≤ u) (hur : u ≤ R) (hj : u ≤ 3*(j:ℝ)) :
    (√d/4)/√(j:ℝ) ≤ inwardGain R d u := by
  have hp : 0 < u := by linarith
  have h1 := hd.trans_le hdR
  have h2 : 0 < (j:ℝ) := by linarith
  have he : √u ≤ 2*√(j:ℝ) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt h2.le]
    exact ⟨by positivity,by linarith⟩
  have hh := arsinh_lower (by positivity : 0 ≤ √d/√u)
    ((div_le_one (by positivity)).mpr (sqrt_le_sqrt (by linarith)))
  rw [tip_formula hd.le hdR,abs_of_neg (by linarith : d-u < 0)]
  apply le_trans _ (hh.trans (arsinh_le_arsinh.mpr ?_))
  · field_simp
    linarith
  have hu1 : √R ≤ √(2*R-d) := sqrt_le_sqrt (by linarith)
  have hu2 : √R ≤ √(2*R-u) := sqrt_le_sqrt (by linarith)
  have hv : R ≤ √(2*R-d)*√(2*R-u) :=
    (le_of_eq ((Real.mul_self_sqrt h1.le).symm)).trans
      (mul_le_mul hu1 hu2 (sqrt_nonneg _) (sqrt_nonneg _))
  have h3 : 0 < -(d-u) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ √d*(R*u) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h1.le) (sqrt_nonneg _)
    _ ≤ √d*((√(2*R-d)*√(2*R-u))*u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hp.le) (sqrt_nonneg _)
    _ = _ := by
      conv_lhs => arg 2;arg 2;rw [←sq_sqrt hp.le]
      ring

end Mimics.Endpoint
