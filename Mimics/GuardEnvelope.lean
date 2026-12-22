module

public import Mimics.GuardGrowth

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Real Work2 Work2.Cutoffs
variable {n p t : ℕ} {x y u b : ℝ}

def timesD (p : ℕ) := 2*p+3
def taper (p : ℕ) (x : ℝ) := sineKernel (x/2)^(2*timesD p) * chi (x/100)
def gain (p : ℕ) := (2/π)^(2*timesD p)
def amp (p : ℕ) (y x : ℝ) := cheb p (lens y x)^2 * taper p x

theorem gain_pos (p) : 0 < gain p := by unfold gain;positivity

theorem amp_nn (p) (y x : ℝ) : 0 ≤ amp p y x := by
  rw [amp,taper,pow_mul]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (chi_nonneg _))

theorem amp_low (hx : |x| ≤ 1) (hs : 0 < u) (hu : u ≤ 1/2)
    (hy : 1 + 16*u^2 ≤ y) (p : ℕ) :
    exp (2*((p:ℝ)*u))*gain p/8 ≤ amp p y x := by
  have h₁ := guard_growth hx hs hu hy p
  have h₂ : exp (2*((p:ℝ)*u)) ≤ 4*cheb p (lens y x)^2 := by
    rw [two_mul,Real.exp_add]
    nlinarith [exp_pos (p*u)]
  have h₃ : gain p ≤ sineKernel (x/2)^(2*timesD p) :=
    pow_le_pow_left₀ (by positivity) (sinc_core hx) _
  have h₄ := gain_pos p
  rw [amp,taper]
  calc
    _ = (exp (2*((p:ℝ)*u))/4) * (gain p * (1/2)) := by ring
    _ ≤ _ := mul_le_mul (by linarith)
      (mul_le_mul h₃ (chi_core hx) (by norm_num) (h₄.le.trans h₃))
      (by positivity) (sq_nonneg _)

theorem cancel_power (hx : 0 < x) (p : ℕ) :
    ((x^2)^p)^2 * ((2/π)/x)^(2*timesD p) = gain p / x^6 := by
  rw [div_pow,gain,timesD,show 2*(2*p+3) = (2*p)*2+6 by omega,
    pow_add x,←pow_mul,←pow_mul]
  field_simp
  rw [mul_assoc]

theorem amp_high (hy : 1 ≤ y) (hx : y ≤ |x|) (p : ℕ) :
    amp p y x ≤ gain p / |x|^6 := by
  have ht := hy.trans hx
  have hp : 0 < |x| := by linarith
  rw [amp,taper,←sq_abs, pow_mul,←sq_abs (sineKernel _),←pow_mul,←cancel_power hp]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (guard_decay hy hx p) _)
    ((mul_le_of_le_one_right (by positivity) (chi_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (sinc_exterior ht) _))
    (mul_nonneg (by positivity) (chi_nonneg _)) (sq_nonneg _)

end Mimics.Pattern
