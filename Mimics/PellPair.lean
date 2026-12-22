module

public import Mimics.WindowError

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Real Work2 Work2.Cutoffs
variable {n p t : ℕ} {x y u b : ℝ}

/-- Polynomial Chebyshev pair, so that no square roots enter the spectral argument. -/
def pell (x : ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.rec (1,0) (fun _ v => (x*v.1+(x^2-1)*v.2, v.1+x*v.2)) n

def cheb (n : ℕ) (x : ℝ) := (pell x n).1
def auxC (n : ℕ) (x : ℝ) := (pell x n).2

theorem cheb_step (n : ℕ) (x : ℝ) :
    cheb (n+1) x = x*cheb n x+(x^2-1)*auxC n x := rfl
theorem aux_step (n : ℕ) (x : ℝ) :
    auxC (n+1) x = cheb n x + x*auxC n x := rfl

theorem pell_one (n : ℕ) (x : ℝ) : cheb n x ^2 - (x^2-1)*auxC n x ^2 = 1 := by
  induction n with
  | zero => change (1:ℝ)^2 - (x^2-1)*0^2 = 1;ring
  | succ n ih =>
    rw [cheb_step,aux_step]
    refine Eq.trans ?_ ih
    ring

theorem cheb_unit (n : ℕ) (h : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  have hu : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
  nlinarith [pell_one n x,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
    (sq_nonneg (auxC n x)),sq_abs (cheb n x)]

theorem pell_power (n : ℕ) (h : u^2 = x^2-1) :
    cheb n x + u*auxC n x = (x+u)^n := by
  induction n with
  | zero => change 1 + u*0 = (x+u)^0;ring
  | succ n ih =>
    rw [cheb_step,aux_step,pow_succ (x+u),←ih,←h]
    ring

theorem cheb_pair (n : ℕ) (h : 1 ≤ x^2) :
    2*cheb n x = (x+√(x^2-1))^n + (x-√(x^2-1))^n := by
  have he := sq_sqrt (sub_nonneg.mpr h)
  rw [sub_eq_add_neg x,←pell_power n he,←pell_power n ((neg_sq _).trans he)]
  ring

theorem cheb_low (n : ℕ) (h : 1 ≤ x) :
    (x+√(x^2-1))^n ≤ 2*cheb n x := by
  have hs : √(x^2-1) ≤ x := sqrt_le_iff.mpr ⟨by linarith,by linarith⟩
  rw [cheb_pair n (by nlinarith)]
  exact le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr hs) _)

theorem cheb_high (n : ℕ) (h : 1 ≤ |x|) : |cheb n x| ≤ (2*|x|)^n := by
  have hu : 1 ≤ x^2 := by nlinarith [sq_abs x]
  have hs : |√(x^2-1)| ≤ |x| := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_iff.mpr ⟨abs_nonneg _,by rw [sq_abs];linarith⟩
  have h₁ : |x+√(x^2-1)|^n ≤ (2*|x|)^n :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_add_le x (√(x^2-1))]) _
  have h₂ : |x-√(x^2-1)|^n ≤ (2*|x|)^n :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub x (√(x^2-1))]) _
  have hl := abs_add_le ((x+√(x^2-1))^n) ((x-√(x^2-1))^n)
  rw [←cheb_pair n hu,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow,abs_pow] at hl
  linarith

end Mimics.Pattern
