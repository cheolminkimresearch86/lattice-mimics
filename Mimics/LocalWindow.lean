module

public import Mimics.RoundedProduct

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

def localWindow (N : ℕ) (t : ℝ) :=
  sineKernel t ^ (2*N^2) * chi (t/100)

theorem local_nn (N : ℕ) (t : ℝ) : 0 ≤ localWindow N t := by
  rw [localWindow,pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (chi_nonneg _)

theorem sinc_window (hN : (16:ℝ) ≤ N) (ht : |t| ≤ 1/(16*(N:ℝ)^2)) :
    1/2 ≤ sineKernel t ^ (2*N^2) := by
  have hp : (0:ℝ) < N := by linarith
  have h1 := sinc_lip (π*t) 0
  rw [Mimics.Cycle.sinc_work,sinc_zero,sub_zero,abs_mul,abs_of_pos pi_pos] at h1
  have h2 : -2 ≤ sineKernel t-1 := by linarith [(abs_le.mp (abs_sineKernel_le_one t)).1]
  have hw := one_add_mul_le_pow h2 (2*N^2)
  rw [show 1+(sineKernel t-1)=sineKernel t by ring] at hw
  apply le_trans _ hw
  push_cast
  have h3 : 16*(N:ℝ)^2 * |t| ≤ 1 := by
    rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp ht
  have h4 : -(4*|t|) ≤ sineKernel t-1 :=
    (neg_le_neg (mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg _))).trans
      (abs_le.mp h1).1
  linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (N:ℝ))]

theorem local_low (hN : (16:ℝ) ≤ N) (he : M=N^7) (hn : n ≤ 2*N) (hi : i ∈ win n) :
    1/4 ≤ localWindow N ((i:ℝ)/M) := by
  have hp : (0:ℝ) < N := by linarith
  have hi' : |(i:ℝ)| ≤ 2*N := (window_abs hi).trans (by exact_mod_cast hn)
  have h1 : |(i:ℝ)/M| ≤ 1/(16*(N:ℝ)^2) := by
    rw [he,Nat.cast_pow,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)^7),
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (2*N:ℝ)*(16*(N:ℝ)^2) := by gcongr
      _ = (N:ℝ)^3*32 := by ring
      _ ≤ (N:ℝ)^3*(N:ℝ)^4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (by norm_num : (32:ℝ) ≤ 16^4) (by gcongr)
      _ = _ := by ring
  have h2 : |(i:ℝ)/M| ≤ 1 := h1.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  rw [localWindow,show (1:ℝ)/4=1/2*(1/2) by norm_num]
  exact mul_le_mul (sinc_window hN h1) (chi_core h2) (by norm_num) (by linarith [sinc_window hN h1])

theorem sinc_weight (t : ℝ) : |sineKernel t| * (1+|t|) ≤ 2 := by
  have h := abs_sineKernel_mul_argument_le t
  rw [abs_mul,abs_of_pos pi_pos,←mul_assoc] at h
  nlinarith [abs_sineKernel_le_one t,pi_gt_three,
    mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_three])
      (show 0 ≤ |sineKernel t| * |t| by positivity)]

end Mimics.Endpoint
