module

public import Mimics.LocalWindow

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

open Work2 Work2.Cutoffs Work2.Model
variable {B : ℝ} {o : ℤ}

theorem sinc_far (ht : 1/2 ≤ |t|) : |sineKernel t| ≤ exp (-(1/3)) := by
  have h := abs_sineKernel_mul_argument_le t
  rw [abs_mul,abs_of_pos pi_pos] at h
  have hh : 3/2 ≤ π*|t| := by nlinarith [pi_gt_three]
  exact le_trans (by nlinarith [abs_nonneg (sineKernel t)] : |sineKernel t| ≤ 2/3)
    (by linarith [Real.add_one_le_exp (-(1/3))])

theorem local_split (hN : 16 ≤ N) (t : ℝ) :
    localWindow N t * (1+|t|)^6 ≤ 64 * |sineKernel t|^(N^2) := by
  have hn : 6 ≤ N^2 := le_trans (by norm_num : 6 ≤ (16:ℕ)^2) (by gcongr)
  have h0 := abs_nonneg (sineKernel t)
  have h1 : sineKernel t ^ (2*N^2) ≤ |sineKernel t| ^ (6+N^2) := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_pow_of_le_one h0 (abs_sineKernel_le_one _) (by omega)
  rw [localWindow]
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _) (chi_le_one (t/100)))
      (by positivity : 0 ≤ (1+|t|)^6)).trans
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1+|t|)^6)).trans
  rw [pow_add,mul_right_comm,←mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (sinc_weight t) 6).trans
    (by norm_num)) (by positivity)

theorem local_high (hN : 16 ≤ N) (t : ℝ) :
    localWindow N t * (1+|t|)^6 ≤ 64 :=
  (local_split hN t).trans (mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _)))

theorem local_far (hN : 16 ≤ N) (ht : 1/2 ≤ |t|) :
    localWindow N t * (1+|t|)^6 ≤ 64 * exp (-((N:ℝ)^2)/3) := by
  apply (local_split hN t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show -((N:ℝ)^2)/3= ((N^2:ℕ):ℝ)*(-(1/3)) by push_cast;ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (sinc_far ht) _

theorem exponent_far (hN : (1024:ℝ) ≤ N) :
    exp (24*N) * exp (-((N:ℝ)^2)/3) ≤ exp (-232*log N) := by
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [log_le_self (Nat.cast_nonneg (α:=ℝ) N)]

theorem absorb_fixed (hN : (16:ℝ) ≤ N) :
    64 * exp (-232*log N) ≤ (1/(N:ℝ)^40)*(1/4) := by
  have hp : (0:ℝ) < N := by linarith
  rw [neg_mul,Real.exp_neg,show 232*log N = (↑(232:ℕ):ℝ) * log N by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h : 256 ≤ (N:ℝ)^192 := by
    have h1 : (N:ℝ)^2 ≤ (N:ℝ)^192 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  rw [show (N:ℝ)^232=(N:ℝ)^40*(N:ℝ)^192 by ring]
  field_simp
  linarith

end Mimics.Endpoint
